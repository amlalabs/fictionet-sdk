import Dns.Facts.DoNothing
import Dns.Facts.Liveness
import Dns.Facts.Roles

section

namespace Dns
namespace Opcode
end Opcode
namespace Rcode
end Rcode
namespace RRType
end RRType
namespace RRClass
end RRClass
section
set_option maxRecDepth 8192
def sampleQuery : Message := ⟨sampleHeader, [⟨[[97]], 1, 1⟩], [], [], []⟩
def sampleNs : RR := ⟨[[116]], 2, 1, 60, .ns [[110]]⟩
def sampleSoa : RR := ⟨[], 6, 1, 3600, .soa [[110]] [[114]] 1 60 30 3600 90⟩
def sampleAlias : RR := ⟨[[97]], 5, 1, 60, .cname [[116]]⟩
def sampleFull (answers authority : List RR) (code : Fin 16 := 0)
    (aa : Bool := false) : Message :=
  ⟨{ sampleHeader with qr := true, aa := aa, rcode := code },
    sampleQuery.question, answers, authority, []⟩

/-! RFC 1034 4.3.2 step 3a and RFC 4035 2.5: a query for `a` RRSIG answered
with an RRSIG and a CNAME to `t`, both owned by `a`; `t` is a zone cut.
`TerminalAnswer` reads the answer as given: a CNAME in it was followed. The
zone rules decide whether the CNAME belongs there (`BesideCnameAnswers`: an
RRSIG beside the CNAME at the node answers without it). -/

def sigQuery : Message := ⟨sampleHeader, [⟨[[97]], 46, 1⟩], [], [], []⟩
def sigA : RR := ⟨[[97]], 46, 1, 60, .unknown [0]⟩
def sigFull (answers authority : List RR) : Message :=
  ⟨{ sampleHeader with qr := true, aa := true }, sigQuery.question, answers, authority, []⟩

def inDomainGlue : RR := ⟨[[110], [116]], 1, 1, 60, .a 1⟩
def siblingGlue : RR := ⟨[[115]], 1, 1, 60, .a 2⟩
/-- A complete two-answer packet: one extension RR followed by an A RR
whose owner points into the preceding RDATA. The first RDATA starts at 23. -/
def extensionPacket (type : Nat) (data : Bytes) (target : Nat) : Bytes :=
  [0, 0, 128, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] ++ beBytes 2 type ++
  [0, 1, 0, 0, 0, 60] ++ beBytes 2 data.length ++ data ++
  [192, target.toUInt8, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4]

end
section RfcExamples
set_option maxRecDepth 8192

def compressionDiagram : Bytes :=
  List.replicate 20 0 ++ [1, 70, 3, 73, 83, 73, 4, 65, 82, 80, 65, 0] ++
  List.replicate 8 0 ++ [3, 70, 79, 79, 192, 20] ++
  List.replicate 18 0 ++ [192, 26] ++ List.replicate 26 0 ++ [0]

/-- A query whose QNAME starts with the extended label octet 0x41
(RFC 6891 section 5). -/
def binaryLabelQuery : Bytes :=
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 65, 0, 0, 1, 0, 1]

/-- An OPT RR in the answer section, then an authority RR whose owner
starts with 0x41. Decoding stops at the OPT RR (RFC 6891 6.1.1), but the
message still places the binary label. -/
def optThenBinaryLabel : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] ++ [0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0] ++
    [65, 8, 170, 0]

/-- An SOA RR whose MNAME is a pointer to no prior name and whose RNAME
starts with 0x41. Decoding stops at the pointer (RFC 1035 4.1.4); the
pointer still ends MNAME, so RNAME is a name field with a binary label. -/
def soaPointerThenBinaryLabel : Bytes :=
  [0, 0, 128, 0, 0, 0, 0, 1, 0, 0, 0, 0] ++
    [0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 4, 192, 100, 65, 0]

/-- The extended label 0x42 is not a binary label: decoding rejects it, and
section 5's MUST does not cover passing it. -/
def extendedLabelQuery : Bytes :=
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 66, 0, 0, 1, 0, 1]

/-- A forwarder that passes only a valid query for `abc` meets the rule. -/
def abcQuery : Bytes :=
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 97, 98, 99, 0, 0, 1, 0, 1]

/-- A question name that is a pointer to offset 0, where the header's first
octet is 0x41. Decoding stops at the pointer (no prior name there), but a
receiver that follows it reads a binary label (RFC 1035 4.1.4). -/
def pointerToHeaderBinaryLabel : Bytes :=
  [65, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 192, 0, 0, 1, 0, 1]

/-- A question name that points into a TXT RDATA, at the octet 0x41. -/
def pointerToRDataBinaryLabel : Bytes :=
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 192, 30, 0, 1, 0, 1] ++
    [0, 0, 16, 0, 1, 0, 0, 0, 0, 0, 3, 2, 65, 8]

/-- RFC 8020 section 2's example: a cached name error for `foo.example`. -/
def fooExample : Name := [asciiLabel "foo", asciiLabel "example"]

def fooDenied : NegativeEntry :=
  { name := fooExample, rclass := 1, denial := .nameError,
    soa := ⟨[asciiLabel "example"], 6, 1, 3600, .unknown []⟩,
    denialRecords := [], signatures := [], cached := 100, expires := 3700 }

/-- RFC 5452 9.1: a response from the queried address to the querying
address and port, with the query's ID and question, matches. One from
another address, one to another port, and one without the question do not. -/
def stubQuery : Message :=
  ⟨⟨7, false, 0, false, false, true, false, 0, 0⟩, [⟨fooExample, 1, 1⟩], [], [], []⟩

def stubReply : Message :=
  ⟨⟨7, true, 0, false, false, true, true, 0, 3⟩,
    [⟨[asciiLabel "FOO", asciiLabel "example"], 1, 1⟩], [], [], []⟩

end RfcExamples
end Dns

end

section

namespace Dns.Satisfiable
open Dns.Encode Dns.Run Dns.Resolver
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

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
/-- An `Encodes` from its three parts with the decoded message itself. -/
theorem encodes_of {m : Message} {bs : Bytes} (hd : decode bs = .ok m)
    (hl : m.literalSpelling bs = true) (hs : SenderRules m) : Encodes m bs :=
  ⟨⟨m, hd, rfl⟩, hl, hs⟩

theorem dec_q1 : decode (b q1) = .ok q1 := of_okIs (by decide +kernel)
theorem lit_q1 : q1.literalSpelling (b q1) = true := by decide +kernel
theorem lit_q2 : q2.literalSpelling (b q2) = true := by decide +kernel
theorem dec_q6 : decode (b q6) = .ok q6 := of_okIs (by decide +kernel)
theorem lit_q6 : q6.literalSpelling (b q6) = true := by decide +kernel
theorem dec_q7 : decode (b q7) = .ok q7 := of_okIs (by decide +kernel)
theorem lit_q7 : q7.literalSpelling (b q7) = true := by decide +kernel
theorem dec_q10 : decode (b q10) = .ok q10 := of_okIs (by decide +kernel)
theorem lit_q10 : q10.literalSpelling (b q10) = true := by decide +kernel
theorem dec_r10 : decode (b r10) = .ok r10 := of_okIs (by decide +kernel)
theorem lit_r10 : r10.literalSpelling (b r10) = true := by decide +kernel
theorem dec_q11 : decode (b q11) = .ok q11 := of_okIs (by decide +kernel)
theorem lit_q11 : q11.literalSpelling (b q11) = true := by decide +kernel
theorem dec_r11 : decode (b r11) = .ok r11 := of_okIs (by decide +kernel)
theorem lit_r11 : r11.literalSpelling (b r11) = true := by decide +kernel

theorem sr_q1 : SenderRules q1 := by sender_rules
theorem enc_q1 : Encodes q1 (b q1) := ⟨⟨q1, dec_q1, rfl⟩, lit_q1, sr_q1⟩
theorem sr_q2 : SenderRules q2 := by sender_rules
theorem enc_q2 : Encodes q2 (b q2) := ⟨⟨q2, dec_q2, rfl⟩, lit_q2, sr_q2⟩
theorem sr_q6 : SenderRules q6 := by sender_rules
theorem enc_q6 : Encodes q6 (b q6) := ⟨⟨q6, dec_q6, rfl⟩, lit_q6, sr_q6⟩
theorem sr_q7 : SenderRules q7 := by sender_rules
theorem enc_q7 : Encodes q7 (b q7) := ⟨⟨q7, dec_q7, rfl⟩, lit_q7, sr_q7⟩
theorem sr_q10 : SenderRules q10 := by sender_rules
theorem sr_r10 : SenderRules r10 := by sender_rules
theorem enc_r10 : Encodes r10 (b r10) := ⟨⟨r10, dec_r10, rfl⟩, lit_r10, sr_r10⟩
theorem sr_q11 : SenderRules q11 := by sender_rules
theorem sr_r11 : SenderRules r11 := by sender_rules
theorem enc_r11 : Encodes r11 (b r11) := ⟨⟨r11, dec_r11, rfl⟩, lit_r11, sr_r11⟩

theorem rt_q10_r10 : ResponseTo q10 r10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r10⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q11_r11 : ResponseTo q11 r11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r11⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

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
theorem qsr_q6 : QuerySenderRules q6 :=
  ⟨sr_q6, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
theorem qsr_q7 : QuerySenderRules q7 :=
  ⟨sr_q7, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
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

theorem axfr_r1 (on : Transport) : AxfrTransportOk q1 on (some r1) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem axfr_r2 (on : Transport) : AxfrTransportOk q2 on (some r2) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem axfr_r4 (on : Transport) : AxfrTransportOk q4 on (some r4) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem axfr_full5 (on : Transport) : AxfrTransportOk q5 on (some full5) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem axfr_r6 (on : Transport) : AxfrTransportOk q6 on (some r6) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem axfr_r7 (on : Transport) : AxfrTransportOk q7 on (some r7) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem axfr_r8 (on : Transport) : AxfrTransportOk q8 on (some r8) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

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

end Dns.Satisfiable

end

section

/-!
# Machine-checked positive and negative witnesses for DNS RFC audit fixes

Every Critical (`CRIT-01`..`CRIT-08`) and Moderate (`MOD-01`..`MOD-09`) rule
updated from the Round 1 adversarial RFC audit (`dns-round1.md`) has both:
1. A **positive witness** proving a valid RFC scenario satisfies the updated
   spec (no deadlock / unsatisfiability); and
2. A **negative witness** proving a concrete RFC-violating scenario is rejected
   (no vacuity).
-/

namespace Dns.AuditWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-- A CNAME or ANY QTYPE is not a TYPE that may be beside a CNAME. -/
theorem not_beside_of {qt : Nat} (h : qt = RRType.cname ∨ qt = RRType.any) : ¬ BesideCnameType qt := by
  rcases h with rfl | rfl <;> decide

/-! ## CRIT-01: Existing names, ENTs, and wildcards must not return NXDOMAIN; wildcard CNAME synthesis -/

@[simp] def entLeafN : Name := nm ["a", "b", "ex"]
@[simp] def entMidN : Name := nm ["b", "ex"]
@[simp] def wcCnameOwnerN : Name := [wildcardLabel] ++ nm ["w", "ex"]
@[simp] def wcQueryN : Name := nm ["foo", "w", "ex"]
@[simp] def targetN : Name := nm ["t", "ex"]

@[simp] def entLeafA : RR := ⟨entLeafN, 1, 1, 300, .a 0xC000025A⟩
@[simp] def wcCnameRR : RR := ⟨wcCnameOwnerN, 5, 1, 300, .cname targetN⟩
@[simp] def targetA : RR := ⟨targetN, 1, 1, 300, .a 0xC0000263⟩
@[simp] def wcSynthCname : RR := ⟨wcQueryN, 5, 1, 300, .cname targetN⟩

@[simp] def auditZoneData : List RR :=
  [soaRR, ns1RR, nsA, wwwA, entLeafA, wcCnameRR, targetA]

@[simp] def entQ : Question := ⟨entMidN, 1, 1⟩
@[simp] def wcQ : Question := ⟨wcQueryN, 1, 1⟩
@[simp] def qEnt : Message := ⟨hdr 101 false 0 false false 0, [entQ], [], [], []⟩
@[simp] def rEntOk : Message := ⟨hdr 101 true 0 true false 0, [entQ], [], [soaSent], []⟩
@[simp] def rEntNx : Message := ⟨hdr 101 true 0 true false 3, [entQ], [], [soaSent], []⟩
@[simp] def rWwwNx : Message := ⟨hdr 1 true 0 true false 3, [wwwQ], [], [soaSent], []⟩
@[simp] def qWc : Message := ⟨hdr 102 false 0 false false 0, [wcQ], [], [], []⟩
@[simp] def rWcOk : Message := ⟨hdr 102 true 0 true false 0, [wcQ], [wcSynthCname], [], []⟩
@[simp] def rWcNx : Message := ⟨hdr 102 true 0 true false 3, [wcQ], [], [soaSent], []⟩
@[simp] def rWcMissingCname : Message := ⟨hdr 102 true 0 true false 0, [wcQ], [], [soaSent], []⟩

theorem auditZoneStructure : ZoneStructure zone 1 auditZoneData := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [auditZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [auditZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [auditZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [auditZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- CRIT-01 positive: ENT `b.ex.` answered with NOERROR + empty answer satisfies
`ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem crit01_pos_ent :
    ZoneAnswerComplete zone 1 auditZoneData qEnt rEntOk ∧
    ZoneWildcardRules zone 1 auditZoneData qEnt rEntOk := by
  have hnc : ∀ c ∈ auditZoneData, c.type.val = RRType.cname → Name.Equiv c.name wcCnameOwnerN := by
    intro c hc ht
    simp [auditZoneData] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    rfl
  have hnd : ∀ d ∈ auditZoneData, d.type.val ≠ 39 := by decide
  constructor
  · refine ⟨auditZoneStructure, by decide, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ x hx _ _ => by cases hx⟩
    · intro qn hqn _ n han _ _ _; simp at hqn; subst hqn; decide
    · intro _ qn hqn _ _ _ n han _ c hc _ hcn hct _
      simp at hqn; subst hqn
      have heq := answerName_nil han
      have hwc := hnc c hc hct
      have h1 : Name.Equiv wcCnameOwnerN entMidN := hwc.symm.trans (hcn.trans heq)
      exact absurd h1 (by decide)
    · intro _ qn hqn _ n han _ _ a ha hac hanm _
      simp at hqn; subst hqn
      have heq := answerName_nil han
      have h1 : Name.Equiv a.name entMidN := hanm.trans heq
      simp [auditZoneData] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_nil han
    have hex : zone.NameExists 1 auditZoneData n := (nameExists_congr heq).mpr (by decide)
    exact ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx => by cases hx⟩⟩

/-- CRIT-01 negative: returning NXDOMAIN for existing `www.ex.` or ENT `b.ex.`
fails `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem crit01_neg_existing_and_ent :
    ¬ ZoneAnswerComplete zone 1 auditZoneData q1 rWwwNx ∧
    ¬ ZoneAnswerComplete zone 1 auditZoneData qEnt rEntNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qEnt rEntNx := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h.2.2.1 wwwQ (by simp) rfl wwwN (.question _ rfl) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) rfl
  · intro h
    exact h.2.2.1 entQ (by simp) rfl entMidN (.question _ rfl) (by decide) (by decide)
      (Or.inr (Or.inr (by decide))) rfl
  · intro h
    exact ((h entQ (by simp) rfl entMidN (.question _ rfl) (by decide)).2.2 (by decide)).1
      (Or.inr (Or.inr (by decide))) rfl

/-- CRIT-01 positive: wildcard CNAME `*.w.ex.` queried with `foo.w.ex. IN A`
synthesizing `foo.w.ex. CNAME t.ex.` (and returning `targetA` for `t.ex.`)
satisfies both `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
@[simp] def rWcOkFull : Message :=
  ⟨hdr 102 true 0 true false 0, [wcQ], [wcSynthCname, targetA], [], []⟩

theorem answerName_wc : ∀ n, AnswerName wcQ rWcOkFull.answer 1 n →
    Name.Equiv n wcQueryN ∨ Name.Equiv n targetN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rWcOkFull] at hr
    rcases hr with rfl | rfl
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

theorem crit01_pos_wildcard_cname :
    ZoneWildcardRules zone 1 auditZoneData qWc rWcOkFull := by
  have hnd : ∀ d ∈ auditZoneData, d.type.val ≠ 39 := by decide
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  rcases answerName_wc n han with heq | heq
  · refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
      fun _ _ => ⟨fun _ => by decide, ?_, fun _ _ _ hb => absurd hb.1 (by decide),
        fun _ _ h => absurd h (by decide), fun hno => absurd ?_ hno⟩,
      fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    · intro src hsrc _ a ha hcls hnm _ _
      obtain ⟨-, -, k, -, hkl, -, -, rfl, w, hw, -, -, hab⟩ := hsrc
      have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
      simp [auditZoneData] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (exfalso; revert hmem; decide)
        | (have hnc : Name.canon n = Name.canon wcQueryN := heq
           have hdrop : ∀ m, (Name.canon n).drop m = (Name.canon wcQueryN).drop m := fun m => by rw [hnc]
           have hk : k = 1 := by
             have hlen : n.length = 3 := by
               have := congrArg List.length hnc; simpa [Name.canon] using this
             have hsub : List.IsSuffix (Name.canon (wildcardLabel :: n.drop k)) (Name.canon wcCnameOwnerN) := hab
             have hlen2 : (wildcardLabel :: n.drop k).length ≤ wcCnameOwnerN.length := by
               have := hsub.length_le; simpa [Name.canon] using this
             have hdrop_eq : (Name.canon n).drop k = Name.canon (n.drop k) := by
               simp [Name.canon, List.map_drop]
             match k with
             | 0 => exfalso; simp at hlen2; omega
             | 1 => rfl
             | 2 =>
               exfalso
               have h2 : Name.canon (n.drop 2) = Name.canon (wcQueryN.drop 2) := by
                 unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 2) hnc
               have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 2))
                   (Name.canon wcCnameOwnerN) := by
                 rw [← h2]; exact hsub
               revert hsub'; decide
             | 3 =>
               exfalso
               have h3 : Name.canon (n.drop 3) = Name.canon (wcQueryN.drop 3) := by
                 unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 3) hnc
               have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 3))
                   (Name.canon wcCnameOwnerN) := by
                 rw [← h3]; exact hsub
               revert hsub'; decide
             | k + 4 =>
               exfalso; have := hkl; omega
           subst hk
           have hdrop1 : Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) := by
             unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
           have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) wcCnameOwnerN := by
             show Name.canon (wildcardLabel :: n.drop 1) = Name.canon wcCnameOwnerN
             show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
             rw [hdrop1]; decide
           have hnm' : Name.Equiv a.name wcCnameOwnerN := hnm.trans hsrc_eq
           simp [auditZoneData] at ha
           rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
           all_goals first
             | (exfalso; revert hnm'; decide)
             | exact ⟨wcSynthCname, by simp, ⟨⟨heq.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩)
    · have hnc : Name.canon n = Name.canon wcQueryN := heq
      have hlen : n.length = 3 := by
        have := congrArg List.length hnc; simpa [Name.canon] using this
      have hdrop1 : Name.Equiv (n.drop 1) (wcQueryN.drop 1) := by
        show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1)
        unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
      have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) wcCnameOwnerN := by
        show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
        rw [show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) from hdrop1]; decide
      refine ⟨wildcardLabel :: n.drop 1,
        ⟨by unfold Name.AtOrBelow; rw [hnc]; decide, fun c hc => by simp at hc⟩,
        fun h => absurd ((nameExists_congr heq).mp h) (by decide),
        1, by decide, by omega, (nameExists_congr hdrop1).mpr (by decide),
        fun j hj1 hj2 => by omega, rfl, (nameExists_congr hsrc_eq).mpr (by decide)⟩
  · have hex : zone.NameExists 1 auditZoneData n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx hxn _ => ?_⟩⟩
    simp [rWcOkFull] at hx
    rcases hx with rfl | rfl
    · exact absurd (hxn.trans heq) (by decide)
    · exact Or.inl ⟨targetA, by simp, sameRR_refl _⟩

/-- CRIT-01 negative: NXDOMAIN for a wildcard-matched name or omitting wildcard
CNAME synthesis on `QTYPE = A` both fail `ZoneWildcardRules`. -/
theorem crit01_neg_wildcard :
    ¬ ZoneWildcardRules zone 1 auditZoneData qWc rWcNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qWc rWcMissingCname := by
  have hwc : WildcardSource zone 1 auditZoneData wcQueryN wcCnameOwnerN := by
    refine ⟨by decide, by decide, 1, by decide, by decide, by decide, ?_, rfl,
      ⟨wcCnameRR, by simp, rfl, by decide, by decide⟩⟩
    intro j hj1 hj2
    have : j = 0 := by omega
    subst this; decide
  have hnd : ¬ zone.DnameMatch 1 auditZoneData wcQueryN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [auditZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.2.2.1 wcCnameOwnerN hwc rfl (by decide) (by decide)
      wcCnameRR (by simp) rfl rfl rfl
    cases hx
  · intro h
    obtain ⟨x, hx, -⟩ := ((h wcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.1 wcCnameOwnerN hwc rfl wcCnameRR (by simp) rfl rfl (Or.inr rfl)
      (fun _ hb => absurd hb.1 (by decide))
    cases hx

/-! ## CRIT-02 / N2: DNAME redirection constrains names below a DNAME -/

@[simp] def dnameOwnerN : Name := nm ["d", "ex"]
@[simp] def dnameSubN : Name := nm ["a", "d", "ex"]
@[simp] def dnameSynthTargetN : Name := nm ["a", "t", "ex"]
@[simp] def dnameRR : RR := ⟨dnameOwnerN, 39, 1, 300, .fields [] [targetN] []⟩
@[simp] def dnameSynthCname : RR := ⟨dnameSubN, 5, 1, 300, .cname dnameSynthTargetN⟩
@[simp] def dnameTargetA : RR := ⟨dnameSynthTargetN, 1, 1, 300, .a 0xC0000277⟩
@[simp] def dnameZoneData : List RR := [soaRR, ns1RR, nsA, dnameRR, dnameTargetA]
@[simp] def dnameQ : Question := ⟨dnameSubN, 1, 1⟩
@[simp] def qDname : Message := ⟨hdr 103 false 0 false false 0, [dnameQ], [], [], []⟩
@[simp] def rDnameOk : Message :=
  ⟨hdr 103 true 0 true false 0, [dnameQ], [dnameRR, dnameSynthCname, dnameTargetA], [], []⟩
@[simp] def rAbsentNoErr : Message :=
  ⟨hdr 2 true 0 true false 0, [nxQ], [], [soaSent], []⟩

theorem answerName_dname : ∀ n, AnswerName dnameQ rDnameOk.answer 1 n →
    Name.Equiv n dnameSubN ∨ Name.Equiv n dnameSynthTargetN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rDnameOk] at hr
    rcases hr with rfl | rfl | rfl
    · simp at ht
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- CRIT-02 / N2 positive: DNAME redirection for `a.d.ex.` with `RCODE = NOERROR`,
copying `dnameRR`, synthesizing `dnameSynthCname`, and following the in-zone
target `a.t.ex.` satisfies `ZoneWildcardRules` through the REAL DNAME branch! -/
theorem crit02_pos_dname : ZoneWildcardRules zone 1 dnameZoneData qDname rDnameOk := by
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  rcases answerName_dname n han with heq | heq
  · have hdm : zone.DnameMatch 1 dnameZoneData n := by
      refine ⟨dnameRR, by simp, rfl, rfl, by decide, ?_, ?_⟩
      · unfold Name.AtOrBelow; rw [show Name.canon n = Name.canon dnameSubN from heq]; decide
      · intro h; exact absurd (heq.symm.trans h) (by decide)
    refine ⟨?_, fun _ hnd => absurd hdm hnd, fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    intro _ d hd _ hdt _ _ _ tgt htg
    simp [dnameZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hdt
    simp at htg; subst htg
    have hsub : n.dnameSubstitute dnameOwnerN targetN = .redirected (n.take 1 ++ targetN) := by
      have hnc : Name.canon n = Name.canon dnameSubN := heq
      have hlen : n.length = 3 := by
        have := congrArg List.length hnc; simpa [Name.canon] using this
      rcases n with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · have hc : [Label.canon l0, Label.canon l1, Label.canon l2] = [[97], [100], [101, 120]] :=
          hnc.trans (by decide)
        simp only [List.cons.injEq] at hc
        obtain ⟨hl0, hl1, hl2, -⟩ := hc
        have hl0len : l0.length = 1 := by
          have := congrArg List.length hl0; simpa [Label.canon] using this
        have hd1 : Label.canon [100] = [100] := by decide
        have hd2 : Label.canon [101, 120] = [101, 120] := by decide
        simp [Name.dnameSubstitute, Name.dnameReplacement, dnameOwnerN, targetN, nm, asciiLabel,
          Name.wireLength, Name.canon, hl1, hl2, hd1, hd2, hl0len]
      · simp at hlen
    change (n.dnameSubstitute dnameOwnerN targetN = .yxdomain → _) ∧
      (∀ n', n.dnameSubstitute dnameOwnerN targetN = .redirected n' → _)
    rw [hsub]
    refine ⟨(fun h => by cases h), fun n' hn' => ?_⟩
    cases hn'
    have hn'eq : Name.Equiv dnameSynthTargetN (n.take 1 ++ targetN) := by
      have hnc : Name.canon n = Name.canon dnameSubN := heq
      have htake1 : Name.canon (n.take 1) = Name.canon (dnameSubN.take 1) := by
        unfold Name.canon; rw [List.map_take, List.map_take]; exact congrArg (List.take 1) hnc
      show Name.canon dnameSynthTargetN = Name.canon (n.take 1 ++ targetN)
      have happ : Name.canon (n.take 1 ++ targetN) = Name.canon (n.take 1) ++ Name.canon targetN :=
        List.map_append ..
      rw [happ, htake1]; decide
    refine ⟨Or.inl rfl, rfl, ⟨dnameRR, by simp, sameRR_refl _⟩,
      ⟨dnameSynthCname, by simp, heq.symm, ⟨rfl, rfl, rfl, targetN, dnameSynthTargetN, rfl, rfl,
        dnameSynthTargetN, by decide, rfl⟩, rfl⟩⟩
  · have hex : zone.NameExists 1 dnameZoneData n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx hxn _ => ?_⟩⟩
    simp [rDnameOk] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd (hxn.trans heq) (by decide)
    · exact absurd (hxn.trans heq) (by decide)
    · exact Or.inl ⟨dnameTargetA, by simp, sameRR_refl _⟩

/-- CRIT-02 negative: non-DNAME absent name `nx.ex.` returning `NOERROR` still
fails `ZoneWildcardRules`. -/
theorem crit02_neg_absent_noerr : ¬ ZoneWildcardRules zone 1 configured q2 rAbsentNoErr := by
  intro h
  have hnd : ¬ zone.DnameMatch 1 configured nxN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [configured] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  have hnx := ((h nxQ (by simp) rfl nxN (.question _ rfl) (by decide)).2.1 (by decide) hnd).2.2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-! ## CRIT-03: Empty Non-Terminal (ENT) wildcard source of synthesis -/

@[simp] def entWcLeafN : Name := nm ["sub"] ++ [wildcardLabel] ++ nm ["ex"]
@[simp] def entWcSrcN : Name := [wildcardLabel] ++ nm ["ex"]
@[simp] def entWcQueryN : Name := nm ["foo", "ex"]
@[simp] def entWcLeafA : RR := ⟨entWcLeafN, 1, 1, 300, .a 0xC0000201⟩
@[simp] def entWcZoneData : List RR := [soaRR, ns1RR, nsA, entWcLeafA]
@[simp] def entWcQ : Question := ⟨entWcQueryN, 1, 1⟩
@[simp] def qEntWc : Message := ⟨hdr 104 false 0 false false 0, [entWcQ], [], [], []⟩
@[simp] def rEntWcNoData : Message := ⟨hdr 104 true 0 true false 0, [entWcQ], [], [soaSent], []⟩
@[simp] def rEntWcNx : Message := ⟨hdr 104 true 0 true false 3, [entWcQ], [], [soaSent], []⟩

theorem entWc_source : WildcardSource zone 1 entWcZoneData entWcQueryN entWcSrcN := by
  refine ⟨by decide, by decide, 1, by decide, by decide, by decide, ?_, rfl,
    ⟨entWcLeafA, by simp, rfl, by decide, by decide⟩⟩
  intro j hj1 hj2
  have : j = 0 := by omega
  subst this; decide

/-- CRIT-03 positive: ENT wildcard `*.ex.` (from `sub.*.ex.`) answered with
NOERROR (NODATA) satisfies `ZoneWildcardRules`. -/
theorem crit03_pos_ent_wildcard : ZoneWildcardRules zone 1 entWcZoneData qEntWc rEntWcNoData := by
  have hnd : ∀ d ∈ entWcZoneData, d.type.val ≠ 39 := by decide
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  have heq := answerName_nil han
  have hnc : Name.canon n = Name.canon entWcQueryN := heq
  have hlen : n.length = 2 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  have hdrop1 : Name.Equiv (n.drop 1) (entWcQueryN.drop 1) := by
    show Name.canon (n.drop 1) = Name.canon (entWcQueryN.drop 1)
    unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
  have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) entWcSrcN := by
    show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon entWcSrcN
    rw [show Name.canon (n.drop 1) = Name.canon (entWcQueryN.drop 1) from hdrop1]; decide
  have hwcN : WildcardSource zone 1 entWcZoneData n (wildcardLabel :: n.drop 1) :=
    ⟨⟨by unfold Name.AtOrBelow; rw [hnc]; decide, fun c hc => by simp at hc⟩,
      fun h => absurd ((nameExists_congr heq).mp h) (by decide),
      1, by decide, by omega, (nameExists_congr hdrop1).mpr (by decide),
      fun j hj1 hj2 => by omega, rfl, (nameExists_congr hsrc_eq).mpr (by decide)⟩
  refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
    fun _ _ => ⟨fun _ => by decide, ?_, fun _ _ _ hb => absurd hb.1 (by decide),
      fun _ _ h => absurd h (by decide), fun hno => absurd ⟨_, hwcN⟩ hno⟩,
    fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
  intro src hsrc _ a ha _ hnm _ _
  obtain ⟨-, -, k, hk0, hkl, -, -, rfl, w, hw, -, -, hab⟩ := hsrc
  have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
  simp [entWcZoneData] at hw
  rcases hw with rfl | rfl | rfl | rfl
  all_goals first
    | (exfalso; revert hmem; decide)
    | (have hk : k = 1 := by
         match k with
         | 0 => omega
         | 1 => rfl
         | 2 =>
           exfalso
           have hdrop2 : Name.canon (n.drop 2) = [] := by simp [List.drop_eq_nil_of_le (by omega : n.length ≤ 2), Name.canon]
           have hsub' : List.IsSuffix [Label.canon wildcardLabel] (Name.canon entWcLeafN) := by
             have h1 : Label.canon wildcardLabel :: Name.canon (n.drop 2) = [Label.canon wildcardLabel] := by rw [hdrop2]
             rw [← h1]; exact hab
           revert hsub'; decide
         | k + 3 => omega
       subst hk
       have hnm' : Name.Equiv a.name entWcSrcN := hnm.trans hsrc_eq
       simp [entWcZoneData] at ha
       rcases ha with rfl | rfl | rfl | rfl <;> exfalso <;> revert hnm' <;> decide)

/-- CRIT-03 negative: returning NXDOMAIN when an ENT wildcard matches fails
`ZoneWildcardRules`. -/
theorem crit03_neg_ent_wildcard_nx : ¬ ZoneWildcardRules zone 1 entWcZoneData qEntWc rEntWcNx := by
  intro h
  have hnd : ¬ zone.DnameMatch 1 entWcZoneData entWcQueryN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [entWcZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp at ht
  exact ((h entWcQ (by simp) rfl entWcQueryN (.question _ rfl) (by decide)).2.1
    (by decide) hnd).1 ⟨entWcSrcN, entWc_source, Or.inr (Or.inr (by decide))⟩ rfl

/-! ## CRIT-04: `ResolverResponseMatches` requires `QR=0` query and `QR=1` response -/

/-- CRIT-04 positive: normal query (`QR=0`) and response (`QR=1`) match. -/
theorem crit04_pos_qr :
    ResolverResponseMatches (client 40000) server server (client 40000) q1 r1 := by
  unfold ResolverResponseMatches; decide

/-- CRIT-04 negative: a reflected query (`QR=0`) with matching 4-tuple, ID, and
question is rejected by `ResolverResponseMatches`. -/
theorem crit04_neg_reflected_query :
    ¬ ResolverResponseMatches (client 40000) server server (client 40000) q1
      { r1 with header := { r1.header with qr := false } } := by
  intro h
  exact absurd h.2.1 (by decide)

/-! ## CRIT-05: DNSSEC authority records required when `DO=1` (enabling `TC=1`) -/

@[simp] def qNxDo1 : Message :=
  ⟨hdr 105 false 0 false false 0, [nxQ], [], [], [.opt ⟨512, 0, 0, true, 0, []⟩]⟩
@[simp] def qNxDo0 : Message :=
  ⟨hdr 105 false 0 false false 0, [nxQ], [], [], [.opt ⟨512, 0, 0, false, 0, []⟩]⟩
@[simp] def sampleNsec : RR := ⟨exN, 47, 1, 300, .fields [] [wwwN] [0, 1, 0x40]⟩
@[simp] def fullNxSigned : Message :=
  ⟨hdr 105 true 0 true false 3, [nxQ], [], [soaSent, sampleNsec], [.opt ⟨512, 0, 0, true, 0, []⟩]⟩

/-- CRIT-05 positive: when `DO=1`, an `NSEC` RR in the authority section of an
NXDOMAIN response satisfies `AuthorityRequired`, permitting `TC=1` truncation. -/
theorem crit05_pos_dnssec_authority : AuthorityRequired qNxDo1 fullNxSigned sampleNsec :=
  Or.inl ⟨Or.inr ⟨by decide, by decide⟩, Or.inl (by decide)⟩

/-- CRIT-05 negative: when `DO=0`, `NSEC` does not satisfy `AuthorityRequired`. -/
theorem crit05_neg_no_do : ¬ AuthorityRequired qNxDo0 fullNxSigned sampleNsec := by
  rintro (⟨h | ⟨hdo, -⟩, -⟩ | ⟨ht, -⟩)
  · exact absurd h (by decide)
  · exact absurd hdo (by decide)
  · exact absurd ht (by decide)

/-! ## CRIT-06: RFC 9619 `QDCOUNT > 1` requires `FORMERR` even without EDNS -/

@[simp] def qMultiNoEdns : Message :=
  ⟨hdr 106 false 0 false false 0, [wwwQ, nxQ], [], [], []⟩
@[simp] def rMultiFormErr : Message :=
  ⟨hdr 106 true 0 false false 1, [], [], [], []⟩
@[simp] def rMultiNoErr : Message :=
  ⟨hdr 106 true 0 false false 0, [], [], [], []⟩

theorem sr_rMultiFormErr : SenderRules rMultiFormErr := by sender_rules

/-- CRIT-06 positive: non-EDNS query with `QDCOUNT = 2` answered with `FORMERR`
satisfies `ResponseTo`. -/
theorem crit06_pos_non_edns_formerr : ResponseTo qMultiNoEdns rMultiFormErr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rMultiFormErr⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

/-- CRIT-06 negative: non-EDNS query with `QDCOUNT = 2` answered with `NOERROR`
fails `ResponseTo`, and staying silent fails `ServedOk`. -/
theorem crit06_neg_non_edns_noerr_and_silent :
    ¬ ResponseTo qMultiNoEdns rMultiNoErr ∧
    ¬ ServedOk responder ⟨.udp, other, server, b qMultiNoEdns, none, false⟩ := by
  constructor
  · intro h
    have hfe := h.2.2.2.2.2.2.1 (by decide)
    exact absurd hfe (by decide)
  · intro h
    have hd : decodeWith true (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
    have hsome := h.2.2.1 (fun _ hc => by cases hc) qMultiNoEdns hd rfl (by decide)
    cases hsome

/-! ## CRIT-07: `NegativeCacheServes` respects local TTL capping (`≤ e.expires - now`) -/

@[simp] def soaBigTtl : RR := { soaRR with ttlRaw := 86400 }
@[simp] def negCapped : NegativeEntry := ⟨nxN, 1, .nameError, soaBigTtl, [], [], 0, 3600⟩
@[simp] def rCappedOk : Message :=
  ⟨hdr 107 true 0 false false 3, [subQ], [], [{ soaBigTtl with ttlRaw := 100 }], []⟩
@[simp] def rCappedTooHigh : Message :=
  ⟨hdr 107 true 0 false false 3, [subQ], [], [{ soaBigTtl with ttlRaw := 101 }], []⟩

/-- CRIT-07 positive: serving a capped negative cache entry (`expires = 3600`)
at `now = 3500` with SOA TTL `100` satisfies `NegativeCacheServes`. -/
theorem crit07_pos_capped : NegativeCacheServes 3500 [negCapped] negCapped q11 rCappedOk := by
  refine ⟨List.mem_singleton_self _, by decide, by simp, ?_, rfl,
    ⟨{ soaBigTtl with ttlRaw := 100 }, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩,
      by decide⟩,
    fun h => by simp [Message.dnssecOk] at h, fun _ _ y hy => by simp at hy; subst hy; decide⟩
  intro qn hqn; simp at hqn; subst hqn
  exact ⟨rfl, show Name.AtOrBelow subN nxN by decide⟩

/-- CRIT-07 negative: serving SOA TTL `101` past remaining lifetime `100` fails
`NegativeCacheServes`. -/
theorem crit07_neg_exceeds_cap :
    ¬ NegativeCacheServes 3500 [negCapped] negCapped q11 rCappedTooHigh := by
  intro h
  obtain ⟨s, hs, -, hle⟩ := h.2.2.2.2.2.1
  simp at hs; subst hs
  exact absurd hle (by decide)

/-! ## CRIT-08: `LookupOk` binds `l.result` to `l.usedReply` and rejects empty lookups -/

/-- CRIT-08 positive: `l1` with matching `.data [wwwA]` satisfies `LookupOk`. -/
theorem crit08_pos_lookup : LookupOk requestor l1 := lookup_l1

/-- CRIT-08 negative: returning `.nameError` for a `NOERROR` answer or doing
nothing (`log = []`, `result = none`) both fail `LookupOk`. -/
theorem crit08_neg_inverted_and_empty :
    ¬ LookupOk requestor { l1 with result := some .nameError } ∧
    ¬ LookupOk requestor ⟨wwwQ, [], none, none, 0, ([], []), ([], []), 0, [], none, 0, false⟩ := by
  constructor
  · intro h
    have ha : ({ l1 with result := some .nameError } : Lookup).Answers true 1 0 q1 r1 :=
      answers_of (by decide +kernel)
    obtain ⟨res, hres, hgen⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 q1 r1 rfl ha
    cases hres
    obtain ⟨rs, hne, -⟩ := (hgen.2.2 rfl).1 ⟨wwwA, by simp, ⟨.question _ rfl, Or.inr rfl, Or.inl rfl⟩⟩
    cases hne
  · intro h
    rcases h.2.2.2.2.2.2.2.2.2.2.2.2.1 with ht | hr
    · exact absurd ht (by decide)
    · cases hr

/-! ## MOD-01: UDP size & AD rules on `FORMERR` in `ServedOk` / `NonEdnsServedOk` -/

@[simp] def r3WithAd : Message :=
  { r3 with header := { r3.header with z := 2 } }

/-- MOD-01 positive: compliant `FORMERR` replies (`s3` and `t2`) satisfy
`ServedOk` and `NonEdnsServedOk`. -/
theorem mod01_pos_formerr :
    ServedOk responder s3 ∧ NonEdnsServedOk Roles.plainResponder Roles.t2 :=
  ⟨served_s3, Roles.served_t2⟩

/-- MOD-01 negative: an oversized (>512 B) UDP `FORMERR` reply fails both
`ServedOk` and `NonEdnsServedOk`. -/
theorem mod01_neg_oversized_formerr :
    ¬ ServedOk responder { s3 with reply := some (server, other, List.replicate 600 0) } ∧
    ¬ NonEdnsServedOk Roles.plainResponder
        { Roles.t2 with reply := some (Roles.server3, other, List.replicate 600 0) } := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := decT_q3
    obtain ⟨-, -, -, hfe, -⟩ := h.2.2.2 server other (List.replicate 600 0) rfl
    obtain ⟨r, -, -, -, -, hlen, -⟩ := hfe e he
    have hrec : recoveredOpt true (b q3) = none := recOpt_q3
    change (List.replicate 600 (0 : UInt8)).length ≤
      match recoveredOpt true (b q3) with | some o => max 512 o.udpPayloadSize.val | none => 512 at hlen
    rw [hrec] at hlen
    exact absurd hlen (by decide)
  · intro h
    obtain ⟨-, -, -, hfe, -⟩ := h.2.2 Roles.server3 other (List.replicate 600 0) rfl
    obtain ⟨r, -, -, -, hlen, -⟩ := hfe (by rw [show Roles.plainResponder.opq = false from rfl,
      show Roles.t2.query = b q3 from rfl, Roles.count_q3']; decide)
    change (List.replicate 600 (0 : UInt8)).length ≤ 512 at hlen
    exact absurd hlen (by decide)

/-! ## MOD-02: Class-specific `rdataFormat` & `SenderRules` for PX/SRV/SVCB/HTTPS -/

@[simp] def chHttpsRR : RR := ⟨wwwN, 65, 3, 60, .unknown [0x42]⟩
@[simp] def inBadSrvRR : RR := ⟨wwwN, 33, 1, 60, .unknown [0x42]⟩
@[simp] def chHttpsMsg : Message := ⟨hdr 108 true 0 true false 0, [wwwQ], [chHttpsRR], [], []⟩
@[simp] def inBadSrvMsg : Message := ⟨hdr 108 true 0 true false 0, [wwwQ], [inBadSrvRR], [], []⟩

/-- MOD-02 positive: non-IN `HTTPS` (65, CH) is treated as `.unknown` and
permitted by `SenderRules`. -/
theorem mod02_pos_non_in_unknown :
    rdataFormat 65 3 = .unknown ∧ rdataFormat 33 3 = .unknown ∧
    rdataFormat 26 3 = .unknown ∧ SenderRules chHttpsMsg :=
  ⟨rfl, rfl, rfl, by sender_rules⟩

/-- MOD-02 negative: IN `HTTPS` is `.svcb` (not `.unknown`), and malformed IN
`SRV` fails `SenderRules`. -/
theorem mod02_neg_in_srv_and_https :
    rdataFormat 65 1 = .svcb ∧ ¬ SenderRules inBadSrvMsg := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨fixed, n, hfd, -⟩ := h.2.2.2.2.1 inBadSrvRR (by simp) rfl rfl
  cases hfd

/-! ## MOD-03: TSIG (`CLASS=ANY, TTL=0, additional only, Error=0 in query, NOTAUTH=9`), CAA flags, NSEC pseudo-types -/

@[simp] def validTsigRR : RR :=
  ⟨wwwN, 250, 255, 0, .fields [] [wwwN]
    [0, 0, 0, 0, 0, 1, 0, 300 % 256, 0, 0, 0, 1, 0, 0, 0, 0]⟩
@[simp] def badTsigQueryRR : RR :=
  ⟨wwwN, 250, 255, 0, .fields [] [wwwN]
    [0, 0, 0, 0, 0, 1, 0, 300 % 256, 0, 0, 0, 1, 0, 16, 0, 0]⟩
@[simp] def notAuthTsigResp : Message :=
  ⟨hdr 109 true 0 false false 9, [wwwQ], [], [], [.rr validTsigRR]⟩
@[simp] def tsigInAnswerResp : Message :=
  ⟨hdr 109 true 0 false false 0, [wwwQ], [validTsigRR], [], []⟩
@[simp] def badCaaResp : Message :=
  ⟨hdr 109 true 0 true false 0, [wwwQ],
    [⟨wwwN, 257, 1, 60, .fields [1] [] [5, 105, 115, 115, 117, 101]⟩], [], []⟩
@[simp] def badNsecResp : Message :=
  ⟨hdr 109 true 0 true false 0, [wwwQ],
    [⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0, 0x40]⟩], [], []⟩
@[simp] def badTsigQuery : Message :=
  ⟨hdr 109 false 0 false false 0, [wwwQ], [], [], [.rr badTsigQueryRR]⟩

/-- MOD-03 positive: a TSIG response with `RCODE = NOTAUTH (9)` and valid
additional `TSIG` (`CLASS = ANY`, `TTL = 0`) satisfies `SenderRules`. -/
theorem mod03_pos_notauth_tsig : SenderRules notAuthTsigResp := by
  refine ⟨by decide, Or.inr (Or.inl ⟨rfl, by decide⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    tail_of_dropLast _ _ (by decide), ?_⟩
  all_goals simp +decide

/-- MOD-03 negative: TSIG in Answer fails `SenderRules`, CAA with reserved flag
bit set and NSEC with pseudo-type OPT (41) bit set fail `RDataOnLoad` (N17),
and query TSIG with nonzero Error fails `QuerySenderRules`. -/
theorem mod03_neg_tsig_caa_nsec :
    ¬ SenderRules tsigInAnswerResp ∧
    ¬ RDataOnLoad ⟨wwwN, 257, 1, 60, .fields [1, 5, 105, 115, 115, 117, 101] [] [97]⟩ ∧
    ¬ RDataOnLoad ⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0x02, 0x40]⟩ ∧
    ¬ QuerySenderRules badTsigQuery := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro h; exact h.2.2.2.2.2.2.2.1 validTsigRR (by simp) rfl
  · intro h
    have herr := h.2.2.2.2 badTsigQueryRR (by simp) rfl _ _ _ rfl
    exact absurd herr (by decide)

/-! ## MOD-04: `AaCovers` out-of-bailiwick guard & `CacheUpdate` RRSIG (46) guard -/

@[simp] def bankRR : RR := ⟨nm ["bank", "com"], 1, 1, 300, .a 0x06060606⟩
@[simp] def poisonedResp : Message :=
  ⟨hdr 110 true 0 true false 0, [wwwQ], [bankRR, wwwA], [], []⟩
@[simp] def iqueryResp : Message :=
  ⟨hdr 110 true 1 true false 0, [], [wwwA], [], []⟩
@[simp] def rrsigRR : RR := ⟨wwwN, 46, 1, 300, .unknown [1, 2, 3]⟩
@[simp] def respAuthRrsig : Message :=
  ⟨hdr 110 true 0 true false 0, [wwwQ], [], [rrsigRR], []⟩
@[simp] def badRrsigEntry : CacheEntry := ⟨rrsigRR, .authAuthority, true, 1300⟩

/-- MOD-04 positive: `AaCovers` covers the queried name in standard queries and
the first answer owner when `question = []`. -/
theorem mod04_pos_aa_covers : AaCovers poisonedResp wwwA ∧ AaCovers iqueryResp wwwA := by
  exact ⟨⟨rfl, by simp, by simp [Name.Equiv]⟩, ⟨rfl, by simp, by simp [Name.Equiv]⟩⟩

/-- MOD-04 negative: an out-of-bailiwick record placed first in `answer` when
`question ≠ []` is NOT covered by `AaCovers`, and caching an authority `RRSIG`
(type 46) as `answerable = true` fails `CacheUpdate`. -/
theorem mod04_neg_bailiwick_and_rrsig :
    ¬ AaCovers poisonedResp bankRR ∧
    ¬ CacheUpdate false 1000 [] respAuthRrsig [badRrsigEntry] := by
  constructor
  · intro h
    obtain ⟨-, -, hq⟩ := h
    simp [poisonedResp] at hq
    exact absurd hq (by decide)
  · intro h
    have hsig := h.2.2.2.2.2.2.2.2.2 badRrsigEntry (by simp) rfl (Or.inr rfl)
    rcases hsig with ⟨o, ho, -⟩ | ⟨r, hr, -⟩
    · simp at ho
    · cases hr

/-! ## MOD-05: `NegativeSoaTtl` clamps `SOA.MINIMUM` MSB=1 to 0 -/

@[simp] def soaMsbMin : RR :=
  ⟨exN, 6, 1, 3600, .soa nsN hostmasterN 1 3600 600 86400 ⟨2 ^ 31 + 60, by decide⟩⟩
@[simp] def rMsbZero : Message :=
  ⟨hdr 2 true 0 true false 3, [nxQ], [], [{ soaMsbMin with ttlRaw := 0 }], []⟩
@[simp] def rMsbUnclamped : Message :=
  ⟨hdr 2 true 0 true false 3, [nxQ], [], [{ soaMsbMin with ttlRaw := 3600 }], []⟩

/-- MOD-05 positive: SOA with `MINIMUM` MSB=1 sent with TTL 0 satisfies `NegativeSoaTtl`. -/
theorem mod05_pos_msb_clamped : NegativeSoaTtl zone [soaMsbMin] q2 rMsbZero := by
  intro source hs _ _ _ _
  simp at hs; subst hs
  exact ⟨_, _, _, _, _, _, _, rfl, { soaMsbMin with ttlRaw := 0 }, by simp,
    ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, by decide⟩

/-- MOD-05 negative: sending unclamped TTL 3600 when `SOA.MINIMUM` has MSB=1
fails `NegativeSoaTtl`. -/
theorem mod05_neg_msb_unclamped : ¬ NegativeSoaTtl zone [soaMsbMin] q2 rMsbUnclamped := by
  intro h
  obtain ⟨mn, rn, s, rf, rt, ex, mi, hso, sent, hsent, -, httl⟩ :=
    h soaMsbMin (by simp) rfl rfl (Or.inl rfl)
      ⟨nxQ, by simp, Or.inl rfl, nxN, .question _ rfl, by decide, fun ⟨c, hc, _⟩ => by cases hc⟩
  cases hso
  simp at hsent; subst hsent
  exact absurd httl (by decide)

/-! ## MOD-06: `ResponseTo` checks `q.header.qr = false`; `FormErrReply` preserves recovered `DO` -/

/-- Malformed query bytes: 1 question (`www.ex. A`), 0 answer, 0 authority, 2 additional:
first additional is a valid OPT with `DO = 1` (`0x8000`), second additional is truncated `[0]`. -/
def badQueryWithDo1 : Bytes :=
  [0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2,
   3, 119, 119, 119, 2, 101, 120, 0, 0, 1, 0, 1,
   0, 0, 41, 4, 208, 0, 0, 128, 0, 0, 0,
   0]

@[simp] def rFormErrDo1 : Message :=
  ⟨hdr 7 true 0 false false 1, [wwwQ], [], [], [.opt ⟨1232, 0, 0, true, 0, []⟩]⟩
@[simp] def rFormErrDo0 : Message :=
  ⟨hdr 7 true 0 false false 1, [wwwQ], [], [], [.opt ⟨1232, 0, 0, false, 0, []⟩]⟩

theorem sr_rFormErrDo1 : SenderRules rFormErrDo1 := by sender_rules

/-- MOD-06 positive: `ResponseTo` accepts `QR=0` query (`rt_q1_r1`), and
`FormErrReply` accepts a reply that copies recovered `DO=1`. -/
theorem mod06_pos_qr_and_do :
    ResponseTo q1 r1 ∧ FormErrReply false badQueryWithDo1 rFormErrDo1 := by
  refine ⟨rt_q1_r1, by decide +kernel, by decide +kernel,
    of_isError (by decide +kernel), rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, ?_, ?_, ?_, ?_, sr_rFormErrDo1⟩
  · intro qs hqs
    have hrq : receivedQuestions badQueryWithDo1 = some [wwwQ] := by decide +kernel
    rw [hrq] at hqs; cases hqs; exact Or.inl (by decide)
  · intro _; exact ⟨⟨1232, 0, 0, true, 0, []⟩, by simp, rfl⟩
  · intro qo hqo
    have hro : recoveredOpt false badQueryWithDo1 = some ⟨1232, 0, 0, true, 0, []⟩ := by
      decide +kernel
    rw [hro] at hqo; cases hqo
    exact ⟨⟨1232, 0, 0, true, 0, []⟩, by simp, rfl⟩
  · intro hc
    have hsc : (optScan false badQueryWithDo1).count = 1 := by decide +kernel
    rw [hsc] at hc; cases hc

/-- MOD-06 negative: `ResponseTo` rejects `q.header.qr = true`, and
`FormErrReply` rejects clearing `DO=0` when the query carried a recoverable `DO=1` OPT. -/
theorem mod06_neg_qr_and_do :
    ¬ ResponseTo { q1 with header := { q1.header with qr := true } } r1 ∧
    ¬ FormErrReply false badQueryWithDo1 rFormErrDo0 := by
  constructor
  · intro h; exact absurd h.1 (by decide)
  · intro h
    have hro : recoveredOpt false badQueryWithDo1 = some ⟨1232, 0, 0, true, 0, []⟩ := by
      decide +kernel
    obtain ⟨ro, hro', hdo⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hro
    simp at hro'; subst hro'
    exact absurd hdo (by decide)

/-! ## MOD-07: `GeneralLookupResultRecommended` class check, exact `rs`, and error RCODEs -/

@[simp] def rServFail : Message := ⟨hdr 111 true 0 false false 2, [wwwQ], [], [], []⟩
@[simp] def wwwChA : RR := ⟨wwwN, 1, 3, 300, .a 0xC0000250⟩
@[simp] def rChOnly : Message := ⟨hdr 111 true 0 true false 0, [wwwQ], [wwwChA], [], []⟩

/-- MOD-07 positive: `SERVFAIL` yields `.temporaryFailure`; `CH`-only answer to
an `IN` query (no NS in authority, so a valid NODATA denial) yields `.dataNotFound`. -/
theorem mod07_pos_lookup_result :
    GeneralLookupResultRecommended wwwQ rServFail .temporaryFailure ∧
    GeneralLookupResultRecommended wwwQ rChOnly .dataNotFound := by
  constructor
  · exact ⟨fun h => absurd h (by decide), fun _ _ => rfl, fun h => absurd h (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun h => absurd rfl h, fun _ => ⟨?_, fun _ => ⟨fun _ => rfl, fun hno => absurd ?_ hno⟩⟩⟩
    · rintro ⟨a, ha, -, hc, -⟩
      simp at ha; subst ha
      rcases hc with hc | hc <;> exact absurd hc (by decide)
    · refine ⟨wwwN, rfl, ?_, Or.inr (fun ⟨ns, hns, _⟩ => by cases hns),
        wwwQ, by simp, rfl, rfl, .question _ rfl, fun ⟨c, hc, _, hct⟩ => by simp at hc; subst hc; simp at hct⟩
      intro ht
      obtain ⟨r, hr, hc, -⟩ := ht wwwQ (by simp) (Or.inl rfl)
      simp at hr; subst hr; exact absurd hc (by decide)

/-- MOD-07 negative: `SERVFAIL` cannot return `.nameError`, and `.data` cannot
smuggle an extra forged RR not in `r.answer`. -/
theorem mod07_neg_lookup_result :
    ¬ GeneralLookupResultRecommended wwwQ rServFail .nameError ∧
    ¬ GeneralLookupResultRecommended wwwQ r1 (.data [wwwA, bankRR]) := by
  constructor
  · intro h
    exact absurd (h.2.1 (by decide) (by decide)) (by decide)
  · intro h
    obtain ⟨rs, hrs, hiff⟩ := (h.2.2 rfl).1
      ⟨wwwA, by simp, ⟨.question _ rfl, Or.inr rfl, Or.inl rfl⟩⟩
    cases hrs
    have hmem := (hiff bankRR).mp (by simp)
    simp at hmem

/-! ## MOD-08: `NoHistoryRttOk` allows local-LAN estimates; `AncestorRestartRecommended` allows multi-label cuts -/

/-- MOD-08 positive: 1 s local-LAN initial RTT satisfies `NoHistoryRttOk`, and
restarting 2 labels up (`a.b.ex.` -> `ex.`) satisfies `AncestorRestartRecommended`. -/
theorem mod08_pos_rtt_and_ancestor :
    NoHistoryRttOk .millisecond 1000 ∧
    AncestorRestartRecommended (nm ["a", "b", "ex"]) [nm ["ns", "a", "b", "ex"]]
      (fun _ => []) (some exN) := by
  refine ⟨by decide, fun _ _ => ⟨2, by decide, by decide, rfl⟩⟩

/-- MOD-08 negative: 0 ms and 11 s fail `NoHistoryRttOk`, and restarting at the
same zone (`k = 0`) fails `AncestorRestartRecommended`. -/
theorem mod08_neg_rtt_and_ancestor :
    ¬ NoHistoryRttOk .millisecond 0 ∧
    ¬ NoHistoryRttOk .millisecond 11000 ∧
    ¬ AncestorRestartRecommended (nm ["a", "b", "ex"]) [nm ["ns", "a", "b", "ex"]]
        (fun _ => []) (some (nm ["a", "b", "ex"])) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨k, hk1, hk2, heq⟩ := h (by decide) (fun n hn => by simp at hn; subst hn; exact ⟨rfl, by decide⟩)
  have hlen := congrArg List.length (Option.some.inj heq)
  simp at hlen
  omega

/-! ## MOD-09: `Truncates` permits stripping EDNS0 options from OPT when truncating -/

@[simp] def padOpt : EdnsOption := ⟨12, [0, 0, 0, 0]⟩
@[simp] def fullWithPad : Message :=
  ⟨hdr 112 true 0 true false 0, [wwwQ], [wwwA], [], [.opt ⟨512, 0, 0, false, 0, [padOpt]⟩]⟩
@[simp] def sentStripped : Message :=
  ⟨hdr 112 true 0 true true 0, [wwwQ], [], [], [.opt ⟨512, 0, 0, false, 0, []⟩]⟩
@[simp] def sentFlippedDo : Message :=
  ⟨hdr 112 true 0 true true 0, [wwwQ], [], [], [.opt ⟨512, 0, 0, true, 0, []⟩]⟩

/-- MOD-09 positive: stripping an EDNS0 padding option from OPT when truncating
satisfies `Truncates`. -/
theorem mod09_pos_opt_strip : Truncates fullWithPad sentStripped := by
  refine ⟨rfl, by simp, by simp, by simp, ⟨by simp, ?_⟩⟩
  intro o ho; simp at ho; subst ho
  exact ⟨⟨512, 0, 0, false, 0, [padOpt]⟩, by simp, rfl, rfl, rfl, rfl, rfl, List.nil_sublist _⟩

/-- MOD-09 negative: flipping the OPT `DO` bit during truncation fails `Truncates`. -/
theorem mod09_neg_opt_flip_do : ¬ Truncates fullWithPad sentFlippedDo := by
  intro h
  obtain ⟨fo, hfo, -, -, -, hdo, -⟩ := h.2.2.2.2.2 ⟨512, 0, 0, true, 0, []⟩ (by simp)
  simp at hfo; subst hfo
  exact absurd hdo (by decide)

/-! ## Claude Cross-Model Audit Witnesses (`N1`–`N13`, `N17`, `N18`)

Every Claude counterexample from `audit-claude-dhcp-dns-cx/` is converted into
a permanent machine-checked witness paired with a concrete non-trivial positive
witness exercising each fixed rule's real branch. -/

/-! ### N1 (resp-1): NXDOMAIN at the end of an in-zone CNAME chain -/

@[simp] def anN : Name := nm ["an", "ex"]
@[simp] def goneN : Name := nm ["gone", "ex"]
@[simp] def anCnameGone : RR := ⟨anN, 5, 1, 300, .cname goneN⟩
@[simp] def zdataGone : List RR := [soaRR, ns1RR, nsA, anCnameGone]
@[simp] def anQ : Question := ⟨anN, 1, 1⟩
@[simp] def qAn : Message := ⟨hdr 200 false 0 false false 0, [anQ], [], [], []⟩
@[simp] def rAnNx : Message := ⟨hdr 200 true 0 true false 3, [anQ], [anCnameGone], [soaSent], []⟩
@[simp] def rAnNoErr : Message := ⟨hdr 200 true 0 true false 0, [anQ], [anCnameGone], [soaSent], []⟩

theorem zsGone : ZoneStructure zone 1 zdataGone := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [zdataGone] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [zdataGone] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [zdataGone] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [zdataGone] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht

theorem answerName_anGone : ∀ n, AnswerName anQ [anCnameGone] 1 n →
    Name.Equiv n anN ∨ Name.Equiv n goneN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp at hr; subst hr; cases hrd; exact Or.inr rfl
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- N1 positive (from `resp-1`): RFC 2308 2.1 Type 2 NXDOMAIN after an in-zone
CNAME whose target `gone.ex.` does not exist satisfies both `ZoneAnswerComplete`
and `ZoneWildcardRules`. -/
theorem n1_pos_cname_nxdomain :
    ZoneAnswerComplete zone 1 zdataGone qAn rAnNx ∧
    ZoneWildcardRules zone 1 zdataGone qAn rAnNx := by
  have hnd : ∀ d ∈ zdataGone, d.type.val ≠ 39 := by decide
  have hnowc : ∀ n src, ¬ WildcardSource zone 1 zdataGone n src := by
    rintro n src ⟨-, -, k, -, -, -, -, rfl, w, hw, -, -, hab⟩
    have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
    simp [zdataGone] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> revert hmem <;> decide
  constructor
  · refine ⟨zsGone, by decide, ?_, ?_, fun h => absurd h (by decide),
      fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro qn hqn _ n han _ hex hterm
      simp at hqn; subst hqn
      rcases answerName_anGone n han with heq | heq
      · rcases hterm with h1 | h1 | hno | hb
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd ⟨anCnameGone, by simp, rfl, heq.symm, rfl⟩ hno
        · exact absurd hb.1 (by decide)
      · exact absurd ((nameExists_congr heq).mp hex) (by decide)
    · intro _ qn hqn _ _ _ n han _ c hc _ hcn hct _
      simp at hqn; subst hqn
      simp [zdataGone] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp at hct
      exact ⟨anCnameGone, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    rcases answerName_anGone n han with heq | heq
    · have hex : zone.NameExists 1 zdataGone n := (nameExists_congr heq).mpr (by decide)
      refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨?_, fun x hx _ _ => ?_⟩⟩
      · rintro (h1 | h1 | hno | hb)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd ⟨anCnameGone, by simp, rfl, heq.symm, rfl⟩ hno
        · exact absurd hb.1 (by decide)
      · simp at hx; subst hx; exact Or.inl ⟨anCnameGone, by simp, sameRR_refl _⟩
    · refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
        fun _ _ => ⟨fun ⟨src, hw, _⟩ => absurd hw (hnowc _ _),
          fun src hw => absurd hw (hnowc _ _),
          fun src hw => absurd hw (hnowc _ _),
          fun src hw => absurd hw (hnowc _ _),
          fun _ => ⟨rfl, rfl⟩⟩,
        fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩

/-- N1 negative: answering `an.ex. A` with `[anCnameGone]` and `NOERROR` when
`gone.ex.` does not exist fails `ZoneWildcardRules`. -/
theorem n1_neg_cname_absent_noerr :
    ¬ ZoneWildcardRules zone 1 zdataGone qAn rAnNoErr := by
  intro h
  have hgone : AnswerName anQ rAnNoErr.answer 1 goneN :=
    .cname anCnameGone goneN (by simp) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
  have hnd : ¬ zone.DnameMatch 1 zdataGone goneN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [zdataGone] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> simp at ht
  have hnowc : ¬ ∃ src, WildcardSource zone 1 zdataGone goneN src := by
    rintro ⟨src, -, -, k, -, -, -, -, rfl, w, hw, -, -, hab⟩
    have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
    simp [zdataGone] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> revert hmem <;> decide
  have hnx := ((h anQ (by simp) rfl goneN hgone (by decide)).2.1 (by decide) hnd).2.2.2.2 hnowc
  exact absurd hnx.1 (by decide)

/-! ### N2 (resp-2): DNAME responses cannot omit DNAME/CNAME or return bare NXDOMAIN/NODATA -/

@[simp] def rDnameNx : Message := ⟨hdr 103 true 0 true false 3, [dnameQ], [], [soaSent], []⟩
@[simp] def rDnameNoData : Message := ⟨hdr 103 true 0 true false 0, [dnameQ], [], [soaSent], []⟩

/-- N2 negative (from `resp-2`): bare NXDOMAIN and bare NODATA below a DNAME
both fail `ZoneWildcardRules`. (Positive witness is `crit02_pos_dname` above,
which exercises the real DNAME branch.) -/
theorem n2_neg_dname_nx_and_nodata :
    ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNx ∧
    ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNoData := by
  constructor
  · intro h
    obtain ⟨-, hred⟩ := (h dnameQ (by simp) rfl dnameSubN (.question _ rfl) (by decide)).1
      (by decide) dnameRR (by simp) rfl rfl (by decide) (by decide) (by decide) targetN rfl
    obtain ⟨-, -, ⟨x, hx, -⟩, -⟩ := hred dnameSynthTargetN (by decide)
    cases hx
  · intro h
    obtain ⟨-, hred⟩ := (h dnameQ (by simp) rfl dnameSubN (.question _ rfl) (by decide)).1
      (by decide) dnameRR (by simp) rfl rfl (by decide) (by decide) (by decide) targetN rfl
    obtain ⟨-, -, ⟨x, hx, -⟩, -⟩ := hred dnameSynthTargetN (by decide)
    cases hx

/-! ### N3 (resp-4): `ServedOk` binds zone rules and `NotImpResponse` -/

@[simp] def rLie : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [], [], []⟩
@[simp] def rStatus : Message := ⟨hdr 8 true 2 false false 0, [wwwQ], [], [], []⟩
def sLie : Served := ⟨.udp, client 40007, server, b q7, some (server, client 40007, b rLie), false⟩
def sStatus : Served := ⟨.udp, other, server, b q8, some (server, other, b rStatus), false⟩

/-- N3 positive: `served_s1` (`www.ex. A`) and `served_s8` (STATUS -> NOTIMP)
satisfy `ServedOk responder` with full zone and opcode enforcement. -/
theorem n3_pos_served_ok : ServedOk responder s1 ∧ ServedOk responder s8 :=
  ⟨served_s1, served_s8⟩

/-- N3 negative (from `resp-4`): lying empty NOERROR for `www.ex. A` and
NOERROR for STATUS both fail `ServedOk responder`. -/
theorem n3_neg_lie_and_status :
    ¬ ServedOk responder sLie ∧ ¬ ServedOk responder sStatus := by
  have dec_rLie : decode (b rLie) = .ok rLie := of_okIs (by decide +kernel)
  have dec_rStatus : decode (b rStatus) = .ok rStatus := of_okIs (by decide +kernel)
  constructor
  · intro h
    obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server (client 40007) (b rLie) rfl
    obtain ⟨full, fb, sent, htr, -, hfull⟩ := hdec q7 decT_q7
    -- `sent` decodes `b rLie` to `rLie`, so `sent.canon = rLie.canon` hence `sent.header.tc = false` and `sent.records = []`.
    obtain ⟨hresp, -, -, -, ⟨⟨act, hact, hcan⟩, -, -⟩, -, -, -, htrunc, htcIff, -⟩ := htr
    rw [dec_rLie, Except.ok.injEq] at hact
    subst hact
    have hstc : sent.header.tc = false := by
      have := congrArg (fun m : Message => m.header.tc) hcan
      simpa [Message.canon] using this.symm
    have hans0 : sent.answer = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg (fun m : Message => m.answer.length) hcan
      simpa [Message.canon, rLie] using this.symm)
    have hauth0 : sent.authority = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg (fun m : Message => m.authority.length) hcan
      simpa [Message.canon, rLie] using this.symm)
    have hadd0 : sent.additional = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg (fun m : Message => m.additional.length) hcan
      simpa [Message.canon, rLie] using this.symm)
    have hfopt : full.opt? = none := hresp.2.2.2.2.2.2.2.1 rfl
    have hhh : sent.header.rcode = full.header.rcode := by rw [htrunc.1]
    have hsr : sent.header.rcode = 0 := by
      have := congrArg (fun m : Message => m.header.rcode) hcan
      simpa [Message.canon, rLie] using this.symm
    have hrc : full.rcode = Rcode.noError := by
      unfold Message.rcode; rw [hfopt, ← hhh, hsr]; rfl
    have hza := (hfull.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp at ho)
      (fun ⟨⟨qn, hqn, h⟩, _⟩ => by simp at hqn; subst hqn; revert h; decide)
      (fun ⟨h, _⟩ => by rw [hrc] at h; exact absurd h (by decide)) (zone, 1, configured)
      (by simp [responder])).1
    obtain ⟨x, hx, -⟩ := hza.2.2.2.2.1 hrc wwwQ (by simp) (Or.inl rfl) wwwN (.question _ rfl)
      ⟨(by decide), fun h => absurd h.1 (Dns.Run.not_parentDsAt_of_type (by decide))⟩
      (Or.inr (Or.inr (by decide))) wwwA (by simp) rfl rfl (Or.inl rfl)
    have hnot : x ∉ sent.records := by simp [Message.records, Message.additionalRRs, hans0, hauth0, hadd0]
    have htc_t : sent.header.tc = true := htcIff.mpr ⟨x, by simp [Message.records, hx], Or.inl hx, hnot⟩
    rw [hstc] at htc_t; cases htc_t
  · intro h
    obtain ⟨-, -, -, -, hdec⟩ := h.2.2.2 server other (b rStatus) rfl
    obtain ⟨full, fb, sent, htr, -, hfull⟩ := hdec q8 decT_q8
    have hni := hfull.2.2.2.2.2.1 (by decide) (by decide)
    have hrc : full.rcode = Rcode.notImp := hni.2.2 (fun ⟨o, ho, _⟩ => by simp at ho)
    obtain ⟨hresp, -, -, -, ⟨⟨act, hact, hcan⟩, -, -⟩, -, -, -, htrunc, -, -⟩ := htr
    rw [dec_rStatus, Except.ok.injEq] at hact
    subst hact
    have hhdr : sent.header.rcode = full.header.rcode := by rw [htrunc.1]
    have hsr : sent.header.rcode = 0 := by
      have := congrArg (fun m : Message => m.header.rcode) hcan
      simpa [Message.canon, rStatus] using this.symm
    have hfopt : full.opt? = none := hresp.2.2.2.2.2.2.2.1 rfl
    unfold Message.rcode at hrc
    rw [hfopt, ← hhdr, hsr] at hrc
    exact absurd hrc (by decide)

/-! ### N4 (resp-3): CNAME at QNAME must be copied and in-zone target followed -/

@[simp] def anCnameWww : RR := ⟨anN, 5, 1, 300, .cname wwwN⟩
@[simp] def zdataAlias : List RR := [soaRR, ns1RR, nsA, wwwA, anCnameWww]
@[simp] def rAnNoData : Message := ⟨hdr 201 true 0 true false 0, [anQ], [], [soaSent], []⟩
@[simp] def rAnCnameOnly : Message := ⟨hdr 201 true 0 true false 0, [anQ], [anCnameWww], [], []⟩
@[simp] def rAnFull : Message := ⟨hdr 201 true 0 true false 0, [anQ], [anCnameWww, wwwA], [], []⟩

theorem zsAlias : ZoneStructure zone 1 zdataAlias := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [zdataAlias] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [zdataAlias] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [zdataAlias] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [zdataAlias] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem answerName_anWww : ∀ n, AnswerName anQ rAnFull.answer 1 n →
    Name.Equiv n anN ∨ Name.Equiv n wwwN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rAnFull] at hr
    rcases hr with rfl | rfl
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- N4 positive: answering `an.ex. A` with `[anCnameWww, wwwA]` satisfies
`ZoneAnswerComplete`. -/
theorem n4_pos_cname_followed : ZoneAnswerComplete zone 1 zdataAlias qAn rAnFull := by
  refine ⟨zsAlias, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
  · intro _ qn hqn _ _ _ n han _ c hc _ hcn hct _
    simp at hqn; subst hqn
    simp [zdataAlias] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp at hct
    exact ⟨anCnameWww, by simp, sameRR_refl _⟩
  · intro _ qn hqn _ n han _ hterm a ha _ hanm hsel
    simp at hqn; subst hqn
    rcases answerName_anWww n han with heq | heq
    · rcases hterm with h1 | h1 | hno | hb
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd ⟨anCnameWww, by simp, rfl, heq.symm, rfl⟩ hno
      · exact absurd hb.1 (by decide)
    · have h1 : Name.Equiv a.name wwwN := hanm.trans heq
      simp [zdataAlias] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨wwwA, by simp, sameRR_refl _⟩

/-- N4 negative (from `resp-3`): omitting the CNAME (`rAnNoData`) or omitting
the in-zone target `wwwA` (`rAnCnameOnly`) both fail `ZoneAnswerComplete`. -/
theorem n4_neg_alias_nodata :
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnNoData ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnCnameOnly := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.1 (Or.inl rfl) anQ (by simp) (Or.inl rfl) (by decide) (by decide)
      anN (.question _ rfl) (by decide) anCnameWww (by simp) rfl rfl rfl (fun hb => absurd hb.1 (by decide))
    cases hx
  · intro h
    have hwww : AnswerName anQ rAnCnameOnly.answer 1 wwwN :=
      .cname anCnameWww wwwN (by simp) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
    obtain ⟨x, hx, hsame⟩ := h.2.2.2.2.1 rfl anQ (by simp) (Or.inl rfl) wwwN hwww (by decide)
      (Or.inr (Or.inr (by decide))) wwwA (by simp) rfl rfl (Or.inl rfl)
    simp at hx; subst hx
    exact absurd hsame.1.2.2.1 (by decide)

/-! ### N5 (resp-5): Parent AA is allowed for DS/NSEC at a zone cut -/

@[simp] def cutSubZ : Name := nm ["sub", "ex"]
@[simp] def cutZone : Zone := ⟨exN, [cutSubZ]⟩
@[simp] def subDs : RR := ⟨cutSubZ, 43, 1, 3600, .unknown [0, 1, 8, 2, 0xAA, 0xBB]⟩
@[simp] def dsQ : Question := ⟨cutSubZ, 43, 1⟩
@[simp] def rDs : Message := ⟨hdr 300 true 0 true false 0, [dsQ], [subDs], [], []⟩
@[simp] def subNsQ : Question := ⟨cutSubZ, 2, 1⟩
@[simp] def rSubNsAa : Message := ⟨hdr 301 true 0 true false 0, [subNsQ], [], [], []⟩

/-- N5 positive (from `resp-5`): RFC 4035 2.6 parent DS at a zone cut with AA set
satisfies `AaOnlyForServedZones`. -/
theorem n5_pos_parent_cut_ds : AaOnlyForServedZones [(cutZone, 1)] rDs := by
  intro _
  refine ⟨fun q hq => ?_, fun a ha _ => ?_⟩
  · simp at hq; subst hq
    exact ⟨(cutZone, 1), by simp, Or.inr ⟨cutSubZ, by simp, rfl, Or.inl rfl⟩, rfl⟩
  · simp at ha; subst ha
    exact ⟨(cutZone, 1), by simp, Or.inr ⟨cutSubZ, by simp, rfl, Or.inl rfl⟩, rfl⟩

/-- N5 negative: AA set on a delegation NS query at a zone cut still fails
`AaOnlyForServedZones` (RFC 2181 6.1, 6.2). -/
theorem n5_neg_parent_cut_ns : ¬ AaOnlyForServedZones [(cutZone, 1)] rSubNsAa := by
  intro h
  obtain ⟨z, hz, hc | ⟨c, hcm, _, hty⟩, -⟩ := (h rfl).1 subNsQ (by simp)
  · simp at hz; subst hz; revert hc; decide
  · simp at hz; subst hz; revert hty; decide

/-! ### N6 (resp-6): `NonEdnsServedOk` forbids silence on `QDCOUNT > 1` -/

def sMultiNonEdns : Served :=
  ⟨.udp, other, Roles.server3, b qMultiNoEdns, some (Roles.server3, other, b rMultiFormErr), false⟩

theorem dec_rMultiFormErr : decode (b rMultiFormErr) = .ok rMultiFormErr := of_okIs (by decide +kernel)
theorem lit_rMultiFormErr : rMultiFormErr.literalSpelling (b rMultiFormErr) = true := by decide +kernel
theorem enc_rMultiFormErr : Encodes rMultiFormErr (b rMultiFormErr) :=
  ⟨⟨rMultiFormErr, dec_rMultiFormErr, rfl⟩, lit_rMultiFormErr, sr_rMultiFormErr⟩

/-- N6 positive: non-EDNS responder replying FORMERR to `QDCOUNT = 2` satisfies
`NonEdnsServedOk`. -/
theorem n6_pos_nonEdns_overflow : NonEdnsServedOk Roles.plainResponder sMultiNonEdns := by
  have hd : decodeWith false (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
  have hc : (optScan false (b qMultiNoEdns)).count = 0 := by decide +kernel
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [sMultiNonEdns, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, Roles.plainResponder]),
    (fun _ h => by cases h),
    (fun h => by simp only [Roles.plainResponder, sMultiNonEdns, hc] at h; omega), ?_⟩
  intro q hq _
  simp only [Roles.plainResponder, sMultiNonEdns, hd, Except.ok.injEq] at hq
  subst hq
  have hl : responderLimit Roles.plainResponder sMultiNonEdns.on qMultiNoEdns = 512 := by decide
  rw [hl]
  exact ⟨rMultiFormErr, some (b rMultiFormErr), rMultiFormErr,
    truncation_whole crit06_pos_non_edns_formerr (by decide) enc_rMultiFormErr (by decide +kernel),
    adResponseRule_of_ad_false _ rfl,
    rfl, ⟨false, by unfold RecursionResponseRules; decide⟩, (fun h => by cases h),
    ⟨by unfold AnswerRRSetsComplete; decide, axfrAnswerOk_of_not (by decide)⟩,
    (by unfold AdditionalAddresses; intro x hx; simp [rMultiFormErr] at hx),
    (fun h => by simp [Roles.plainResponder] at h),
    (fun _ hov => absurd (by decide) hov), cnameLoopSignalled_of_no_cname (by decide)⟩

/-- N6 negative (from `resp-6`): staying silent on `QDCOUNT = 2` fails
`NonEdnsServedOk`. -/
theorem n6_neg_nonEdns_silent :
    ¬ NonEdnsServedOk Roles.plainResponder ⟨.udp, other, Roles.server3, b qMultiNoEdns, none, false⟩ := by
  intro h
  have hd : decodeWith false (b qMultiNoEdns) = .ok qMultiNoEdns := of_okIs (by decide +kernel)
  have hsome := h.2.1 (fun _ hc => by cases hc) qMultiNoEdns hd rfl (by decide)
  cases hsome

/-! ### N7 (res-1): `LookupOk` rejects one-shot give-up and enforces retry backoff -/

/-- N7 positive: `l5` retransmits `1 + 3` times with valid exponential backoff
and satisfies `LookupOk`. -/
theorem n7_pos_retransmitted_lookup : LookupOk requestor l5 := lookup_l5

/-- N7 negative (from `res-1`): giving up after one UDP send (`finish deadPrefix`)
fails `LookupOk`, and retrying faster than `backoff` also fails `LookupOk`. -/
theorem n7_neg_one_shot_and_fast_retry :
    ¬ LookupOk requestor (Liveness.finish Liveness.deadPrefix) ∧
    ¬ LookupOk requestor
      { l5 with log := [.sent 1000 .udp (client 40003) server2 (b q9),
          .sent 1001 .udp (client 40003) server2 (b q9),
          .sent 1002 .udp (client 40003) server2 (b q9),
          .sent 1003 .udp (client 40003) server2 (b q9)] } := by
  constructor
  · intro h
    have hex := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) rfl).2
    exact softError_none (by decide) (by decide) rfl
      (Or.inr ⟨server, by simp [Liveness.finish, Liveness.deadPrefix],
        replyAt_none_of (by simp [Liveness.finish, Liveness.deadPrefix])⟩) rfl rfl
      (fun t c src dst b hm => by simp [Liveness.finish, Liveness.deadPrefix] at hm) hex
  · intro h
    have hbo := h.2.2.2.2.2.1 server2 0 1000 1001 (by decide) (by decide)
      (fun _ _ _ _ ⟨_, _, _, ⟨_, _, _, _, hi⟩, _⟩ => by
        have := List.mem_of_getElem? hi
        simp at this)
    exact absurd hbo (by decide)

/-! ### N8 (res-5): A referral is not reported as `.dataNotFound` -/

@[simp] def refNs : RR := ⟨wwwN, 2, 1, 3600, .ns nsN⟩
@[simp] def rRef : Message := ⟨hdr 7 true 0 false false 0, [wwwQ], [], [refNs], [.rr nsA]⟩
@[simp] def rRealNoData : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [], [soaSent], []⟩
def lRef : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40000) server (b q7),
      .received 1000 .udp server (client 40000) (b rRef)],
    some 1, some .dataNotFound, 1000, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

/-- N8 positive: an unresolved referral maps to `.temporaryFailure`, while a
real NODATA (NOERROR, empty answer, SOA in authority) maps to `.dataNotFound`. -/
theorem n8_pos_referral_temp_fail_and_nodata :
    GeneralLookupResultRecommended wwwQ rRef .temporaryFailure ∧
    GeneralLookupResultRecommended wwwQ rRealNoData .dataNotFound := by
  constructor
  · refine ⟨fun h => absurd h (by decide), fun h => absurd rfl h, fun _ =>
      ⟨(fun ⟨a, ha, _⟩ => by cases ha), fun _ => ⟨fun ⟨n, hd⟩ => ?_, fun _ => rfl⟩⟩⟩
    rcases hd.2.2.1 with ⟨s, hs, hst, -⟩ | hns
    · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
    · exact absurd ⟨refNs, by simp, rfl, rfl⟩ hns
  · refine ⟨fun h => absurd h (by decide), fun h => absurd rfl h, fun _ =>
      ⟨(fun ⟨a, ha, _⟩ => by cases ha), fun _ => ⟨fun _ => rfl, fun hno => absurd ?_ hno⟩⟩⟩
    exact ⟨wwwN, rfl, (fun ht => by obtain ⟨r, hr, -⟩ := ht wwwQ (by simp) (Or.inl rfl); cases hr),
      Or.inl ⟨soaSent, by simp, rfl, rfl⟩, wwwQ, by simp, rfl, rfl, .question _ rfl,
      fun ⟨c, hc, _⟩ => by cases hc⟩

/-- N8 negative (from `res-5`): a referral cannot produce `.dataNotFound` under
`GeneralLookupResultRecommended` or `LookupOk`. -/
theorem n8_neg_referral_not_dataNotFound :
    ¬ GeneralLookupResultRecommended wwwQ rRef .dataNotFound ∧
    ¬ LookupOk requestor lRef := by
  have hnot : ¬ GeneralLookupResultRecommended wwwQ rRef .dataNotFound := by
    intro h
    have htf := ((h.2.2 rfl).2 (fun ⟨a, ha, _⟩ => by cases ha)).2 (by
      rintro ⟨n, -, -, hsoa, -⟩
      rcases hsoa with ⟨s, hs, hst, -⟩ | hns
      · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
      · exact hns ⟨refNs, by simp, rfl, rfl⟩)
    cases htf
  refine ⟨hnot, fun h => ?_⟩
  have ha : lRef.Answers true 1 0 q7 rRef := answers_of (by decide +kernel)
  obtain ⟨res, hres, hgen⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 q7 rRef rfl ha
  cases hres
  exact hnot hgen

/-! ### N9 (res-2): Failure and dead-server caches bounded from admission time -/

def longFail : FailureEntry := ⟨server2.addr, some wwwQ, 1000000, 1000300⟩

/-- N9 positive: admitting `dead` at time 1030 satisfies `FailureCacheAdmit`,
`DeadServerCacheUpdate`, and `dead.Applies 1030`. -/
theorem n9_pos_failure_cache :
    FailureCacheAdmit 1030 dead ∧
    DeadServerCacheUpdate (fun _ => False) 1030 [] [dead] ∧
    dead.Applies 1030 wwwQ server2.addr := by
  refine ⟨⟨rfl, by decide⟩, ⟨?_, ?_, ?_⟩, ⟨by decide, by decide, rfl, fun t ht => by cases ht; exact ⟨rfl, rfl, rfl⟩⟩⟩
  · intro e he; simp at he; subst he; exact ⟨by decide, fun h => by cases h⟩
  · intro e he; simp at he; subst he; exact ⟨by decide, by decide⟩
  · intro e he; simp at he; subst he; exact Or.inr ⟨rfl, by decide⟩

/-- N9 negative (from `res-2`): future-dated `longFail` (`cached = 1000000`)
neither applies at time 0 nor passes `FailureCacheAdmit 0` or `ServerFailureCacheUpdate 0`. -/
theorem n9_neg_future_cached :
    ¬ longFail.Applies 0 wwwQ server2.addr ∧
    ¬ FailureCacheAdmit 0 longFail ∧
    ¬ ServerFailureCacheUpdate 0 [] [longFail] := by
  refine ⟨fun h => absurd h.1 (by decide), fun h => absurd h.1 (by decide), fun h => ?_⟩
  exact absurd (h.2.1 longFail (by simp)).1 (by decide)

/-! ### N10 (res-8): `AnyTransmissionUsableRecommended` agrees with RFC 5452 9.1 -/

/-- N10 positive (from `res-8`): rejecting an off-path response (`other`) and
accepting an on-path response (`server`) both satisfy `AnyTransmissionUsableRecommended`
AND `ResolverResponseValid` simultaneously. -/
theorem n10_pos_compatible_with_5452 :
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] other (client 40000) r1 false ∧
      ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 false) ∧
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 true ∧
      ResolverResponseValid false (client 40000) server server (client 40000) q1 r1 true) := by
  refine ⟨⟨?_, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => Or.inr (by unfold ResolverResponseMatches; decide)⟩⟩
  rintro ⟨q, hq, hm⟩
  simp at hq; subst hq
  exact absurd hm (by unfold ResolverResponseMatches; decide)

/-- N10 negative: rejecting a valid RFC 5452-matching reply fails
`AnyTransmissionUsableRecommended`. -/
theorem n10_neg_rejects_valid_match :
    ¬ AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 false := by
  intro h
  have h1 := h ⟨(client 40000, server, q1), by simp, by unfold ResolverResponseMatches; decide⟩
  cases h1

/-! ### N11 (res-6): `UnpredictableQueryIdentity` rejects a fixed source port -/

def fixedPortWeight : Unit → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat :=
  fun _ _ port => if port.val = 53 then 1 else 0

/-- N11 positive: uniform distribution over all available `QueryPortRange` ports
satisfies `UnpredictableQueryIdentity`. -/
theorem n11_pos_full_range :
    UnpredictableQueryIdentity (History := List Message) (fun _ => False)
      (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0) :=
  unpredictable

/-- N11 negative (from `res-6`): a fixed-port-53 resolver fails
`UnpredictableQueryIdentity` when other ports are available (`unavailable = False`). -/
theorem n11_neg_fixed_port :
    ¬ UnpredictableQueryIdentity (History := Unit) (fun _ => False) fixedPortWeight := by
  intro h
  obtain ⟨c, hc, hport⟩ := h ()
  have h1024 := (hport 0 1024).1 ⟨Or.inr (by decide), id⟩
  simp [fixedPortWeight] at h1024
  omega

/-! ### N12 (res-7): `NegativeCacheServes` requires the exact decremented SOA TTL -/

@[simp] def soaZero : RR := { soaSent with ttlRaw := 0 }
@[simp] def r11z : Message := ⟨hdr 11 true 0 false false 3, [subQ], [], [soaZero], []⟩

/-- N12 positive: serving `n1` at 1100 with exact decremented TTL 210 (`1310 - 1100`)
satisfies `NegativeCacheServes`. -/
theorem n12_pos_exact_decremented : NegativeCacheServes 1100 [n1] n1 q11 r11 := negServes

/-- N12 negative (from `res-7`): serving `n1` at 1100 with TTL 0 instead of 210
fails `NegativeCacheServes`. -/
theorem n12_neg_ttl_zero : ¬ NegativeCacheServes 1100 [n1] n1 q11 r11z := by
  intro h
  obtain ⟨s, hs, -, httl⟩ := h.2.2.2.2.2.1
  simp at hs; subst hs
  exact absurd httl (by decide)

/-! ### N13: Per-address retry limit across fresh IDs & RFC 7766 6.2.4 closed TCP session -/

@[simp] def q9Id (id : Fin (2 ^ 16)) : Message := ⟨hdr id false 0 false false 0, [wwwQ], [], [], []⟩

def l5FreshFlood : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server2 (b (q9Id 10)),
      .sent 8500 .udp (client 40003) server2 (b (q9Id 11)),
      .sent 23500 .udp (client 40003) server2 (b (q9Id 12)),
      .sent 53500 .udp (client 40003) server2 (b (q9Id 13)),
      .sent 113500 .udp (client 40003) server2 (b (q9Id 14))],
    none, some .temporaryFailure, 120000, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

/-- N13 positive: staying silent when a TCP session is closed/unavailable
satisfies `ServedOk`. -/
theorem n13_pos_closed_tcp_silent :
    ServedOk responder { s6 with reply := none, sessionUnavailable := true } :=
  ⟨fun h => absurd (h 1 rfl) (by decide),
    fun h => absurd (h 1 rfl) (by decide),
    fun h => absurd (h 1 rfl) (by decide),
    fun _ _ _ h => by cases h⟩

/-- N13 negative: 5 UDP retransmissions with distinct query IDs to one address
exceeds `1 + retries` (`sendsTo = 5 > 4`) and fails `LookupOk`, and sending a
reply on a closed TCP session fails `ServedOk`. -/
theorem n13_neg_fresh_id_flood_and_closed_tcp_reply :
    ¬ LookupOk requestor l5FreshFlood ∧
    ¬ ServedOk responder { s6 with sessionUnavailable := true } := by
  constructor
  · intro h
    have hle := h.2.2.2.2.2.2.2.2.2.2.2.1 .udp server2 wwwQ
    have h5 : l5FreshFlood.sendsTo .udp server2 wwwQ = 5 := by decide +kernel
    rw [h5] at hle
    exact absurd hle (by decide)
  · intro h
    obtain ⟨hrt, -⟩ := h.2.2.2 server (client 40100) (b r6) rfl
    exact absurd (hrt.2 1 rfl) (by decide)

/-! ### N17 (wire-2) & N18 (wire-1): Relaying CAA/NSEC vs provisioning load & TKEY bit -/

def nsecOpt : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] [0, 6, 0, 0, 0, 0, 0x02, 0x40]⟩
def caaRes : RR := ⟨wwwN, 257, 1, 60, .fields [1, 5, 105, 115, 115, 117, 101] [] [97]⟩
def upstreamRelay : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt, caaRes], [], []⟩
def tkeyBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x40]
def nonMetaBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x80]
def nsecTkey : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] tkeyBitmap⟩
def nsecNonMeta : RR := ⟨wwwN, 47, 1, 60, .fields [] [exN] nonMetaBitmap⟩

/-- N17 positive (from `wire-2`): a resolver relaying upstream CAA (reserved flag
bit set) and NSEC (pseudo-type OPT bit set) satisfies `ResponseTo` and `SenderRules`. -/
theorem n17_pos_relay_upstream_caa_nsec : ResponseTo q7 upstreamRelay := by
  have hsr : SenderRules upstreamRelay := by
    refine ⟨by decide, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      tail_of_dropLast _ _ (by decide), by decide⟩
    all_goals simp +decide [upstreamRelay, nsecOpt, caaRes, Message.records,
      Message.additionalRRs, Message.opt?]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsr⟩ <;>
    simp +decide [upstreamRelay, nsecOpt, caaRes, ResponseQuestions, ResponseRRSetRules,
      SameRRSet, SameRR]

/-- N17 negative: loading CAA with reserved flag bits or NSEC with OPT pseudo-type
bit at provisioning time fails `RDataOnLoad`. -/
theorem n17_neg_load_bad_caa_nsec : ¬ RDataOnLoad caaRes ∧ ¬ RDataOnLoad nsecOpt := by
  decide +kernel

/-- N18 positive: NSEC bitmap with non-meta type 248 (`0x80` in octet 31) passes
`typeBitmapsNoPseudo` and `RDataOnLoad`. -/
theorem n18_pos_non_pseudo_bitmap :
    typeBitmapsNoPseudo nonMetaBitmap = true ∧ RDataOnLoad nsecNonMeta := by
  decide +kernel

/-- N18 negative (from `wire-1`): NSEC bitmap with TKEY (249, `0x40` in octet 31)
fails `typeBitmapsNoPseudo` and `RDataOnLoad`. -/
theorem n18_neg_tkey_rejected :
    typeBitmapsNoPseudo tkeyBitmap = false ∧ ¬ RDataOnLoad nsecTkey := by
  decide +kernel

/-! ### Q1: a CNAME or ANY query ends at the name it asks about

RFC 1034 4.3.2 step 3a follows a CNAME only when "QTYPE doesn't match
CNAME"; otherwise the RRs matching QTYPE are copied and the lookup goes to
step 6. A CNAME query at an alias answers with the CNAME whatever its target
holds, and so does an ANY query at a node whose only RR is the CNAME. -/

/-- With QTYPE CNAME or `*`, the only name an answer reaches is the
question's. -/
theorem answerName_noFollow {qn : Question} {ans : List RR} {cls : Fin (2 ^ 16)} {n : Name}
    (hq : qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any) (h : AnswerName qn ans cls n) :
    Name.Equiv n qn.qname := by
  induction h with
  | question _ he => exact he
  | cname r _ _ _ _ _ _ h1 h2 _ => rcases hq with hq | hq <;> [exact absurd hq h1; exact absurd hq h2]
  | equiv _ _ _ he ih => exact he.symm.trans ih

@[simp] def anQCname : Question := ⟨anN, 5, 1⟩
@[simp] def anQAny : Question := ⟨anN, 255, 1⟩
@[simp] def qAnCname : Message := ⟨hdr 210 false 0 false false 0, [anQCname], [], [], []⟩
@[simp] def qAnAny : Message := ⟨hdr 211 false 0 false false 0, [anQAny], [], [], []⟩
@[simp] def rGoneCname : Message := ⟨hdr 210 true 0 true false 0, [anQCname], [anCnameGone], [], []⟩
@[simp] def rGoneCnameNx : Message := ⟨hdr 210 true 0 true false 3, [anQCname], [anCnameGone], [soaSent], []⟩
@[simp] def rWwwCname : Message := ⟨hdr 210 true 0 true false 0, [anQCname], [anCnameWww], [], []⟩
@[simp] def rWwwAny : Message := ⟨hdr 211 true 0 true false 0, [anQAny], [anCnameWww], [], []⟩
@[simp] def rWwwAnyNoData : Message := ⟨hdr 211 true 0 true false 0, [anQAny], [], [soaSent], []⟩

/-- Q1 positive: a CNAME query at `an.ex.` (CNAME to `gone.ex.`, which does
not exist) answered NOERROR with the CNAME, and a CNAME or ANY query at
`an.ex.` (CNAME to `www.ex.`, which holds an A RR) answered NOERROR with the
CNAME alone, meet `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem q1_pos_cname_any_stop :
    (ZoneAnswerComplete zone 1 zdataGone qAnCname rGoneCname ∧
      ZoneWildcardRules zone 1 zdataGone qAnCname rGoneCname) ∧
    (ZoneAnswerComplete zone 1 zdataAlias qAnCname rWwwCname ∧
      ZoneWildcardRules zone 1 zdataAlias qAnCname rWwwCname) ∧
    (ZoneAnswerComplete zone 1 zdataAlias qAnAny rWwwAny ∧
      ZoneWildcardRules zone 1 zdataAlias qAnAny rWwwAny) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨zsGone, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro _ qn hqn _ ht _ _ _ _ _ _ _ _ _; simp at hqn; subst hqn; exact absurd rfl ht
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have heq := answerName_noFollow (Or.inl rfl) han
      have h1 : Name.Equiv a.name anN := hanm.trans heq
      simp [zdataGone] at ha
      rcases ha with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨anCnameGone, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow (Or.inl rfl) han
    have hex : zone.NameExists 1 zdataGone n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anCnameGone, by simp, sameRR_refl _⟩
  · refine ⟨zsAlias, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro _ qn hqn _ ht _ _ _ _ _ _ _ _ _; simp at hqn; subst hqn; exact absurd rfl ht
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have heq := answerName_noFollow (Or.inl rfl) han
      have h1 : Name.Equiv a.name anN := hanm.trans heq
      simp [zdataAlias] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨anCnameWww, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow (Or.inl rfl) han
    have hex : zone.NameExists 1 zdataAlias n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anCnameWww, by simp, sameRR_refl _⟩
  · refine ⟨zsAlias, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_,
    fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (by decide)⟩
    · intro _ qn hqn _ _ ha _ _ _ _ _ _ _ _; simp at hqn; subst hqn; exact absurd rfl ha
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have heq := answerName_noFollow (Or.inr rfl) han
      have h1 : Name.Equiv a.name anN := hanm.trans heq
      simp [zdataAlias] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact ⟨anCnameWww, by simp, sameRR_refl _⟩
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow (Or.inr rfl) han
    have hex : zone.NameExists 1 zdataAlias n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne, fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anCnameWww, by simp, sameRR_refl _⟩

/-- Q1 negative: NXDOMAIN to the CNAME query at the alias `an.ex.` (which
exists), and NODATA to the ANY query there (leaving out the CNAME RR the
QTYPE selects), fail `ZoneAnswerComplete`. -/
theorem q1_neg_cname_nx_any_nodata :
    ¬ ZoneAnswerComplete zone 1 zdataGone qAnCname rGoneCnameNx ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAnAny rWwwAnyNoData := by
  constructor
  · intro h
    exact h.2.2.1 anQCname (by simp) rfl anN (.question _ rfl) (by decide) (by decide) (Or.inl rfl) (by decide)
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.2.1 rfl anQAny (by simp) (Or.inl rfl) anN (.question _ rfl) (by decide)
      (Or.inr (Or.inl rfl)) anCnameWww (by simp) rfl rfl (Or.inr (Or.inl rfl))
    cases hx

/-! ### Q1 at a wildcard owner: a CNAME or ANY query ends at the name it asks about

A name with no data that the wildcard `*.w.ex.` covers takes the
wildcard's CNAME with its own name as owner (RFC 4592 3.3.1, RFC 1034
4.3.3). A CNAME or ANY query there answers with that CNAME and does not
follow it (RFC 1034 4.3.2 step 3a), whether its target `gone.ex.` does not
exist or its target `t.ex.` holds an A RR. -/

/-- The only wildcard node `foo.w.ex.` can match, in a zone whose only
owners holding the label "*" are `*.w.ex.`, is `*.w.ex.`. -/
theorem wc_src_equiv {conf : List RR}
    (hconf : ∀ w ∈ conf, Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN)
    {n src : Name} (heq : Name.Equiv n wcQueryN) (hsrc : WildcardSource zone 1 conf n src) :
    Name.Equiv src wcCnameOwnerN := by
  obtain ⟨-, -, k, -, hkl, -, -, rfl, w, hw, -, -, hab⟩ := hsrc
  have hmem : Label.canon wildcardLabel ∈ Name.canon w.name := hab.subset (List.mem_cons_self ..)
  have hwn := hconf w hw hmem
  rw [hwn] at hab
  have hnc : Name.canon n = Name.canon wcQueryN := heq
  have hlen : n.length = 3 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  have hk : k = 1 := by
    have hsub : List.IsSuffix (Name.canon (wildcardLabel :: n.drop k)) (Name.canon wcCnameOwnerN) := hab
    have hlen2 : (wildcardLabel :: n.drop k).length ≤ wcCnameOwnerN.length := by
      have := hsub.length_le; simpa [Name.canon] using this
    match k with
    | 0 => exfalso; simp at hlen2; omega
    | 1 => rfl
    | 2 =>
      exfalso
      have h2 : Name.canon (n.drop 2) = Name.canon (wcQueryN.drop 2) := by
        unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 2) hnc
      have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 2))
          (Name.canon wcCnameOwnerN) := by
        rw [← h2]; exact hsub
      revert hsub'; decide
    | 3 =>
      exfalso
      have h3 : Name.canon (n.drop 3) = Name.canon (wcQueryN.drop 3) := by
        unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 3) hnc
      have hsub' : List.IsSuffix (Label.canon wildcardLabel :: Name.canon (wcQueryN.drop 3))
          (Name.canon wcCnameOwnerN) := by
        rw [← h3]; exact hsub
      revert hsub'; decide
    | k + 4 => exfalso; have := hkl; omega
  subst hk
  have hdrop1 : Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) := by
    unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
  show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
  rw [hdrop1]; decide

/-- `*.w.ex.` covers `foo.w.ex.` (and every name Equiv to it) in a zone of
`zone` where `foo.w.ex.` does not exist and `w.ex.` and `*.w.ex.` do. -/
theorem wc_src_of {conf : List RR} {n : Name} (heq : Name.Equiv n wcQueryN)
    (hne : ¬ zone.NameExists 1 conf wcQueryN)
    (hpar : zone.NameExists 1 conf (wcQueryN.drop 1)) (hwc : zone.NameExists 1 conf wcCnameOwnerN) :
    WildcardSource zone 1 conf n (wildcardLabel :: n.drop 1) := by
  have hnc : Name.canon n = Name.canon wcQueryN := heq
  have hlen : n.length = 3 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  have hdrop1 : Name.Equiv (n.drop 1) (wcQueryN.drop 1) := by
    show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1)
    unfold Name.canon; rw [List.map_drop, List.map_drop]; exact congrArg (List.drop 1) hnc
  have hsrc_eq : Name.Equiv (wildcardLabel :: n.drop 1) wcCnameOwnerN := by
    show Label.canon wildcardLabel :: Name.canon (n.drop 1) = Name.canon wcCnameOwnerN
    rw [show Name.canon (n.drop 1) = Name.canon (wcQueryN.drop 1) from hdrop1]; decide
  exact ⟨⟨by unfold Name.AtOrBelow; rw [hnc]; decide, fun c hc => by simp at hc⟩,
    fun h => hne ((nameExists_congr heq).mp h),
    1, by decide, by omega, (nameExists_congr hdrop1).mpr hpar,
    fun j hj1 hj2 => by omega, rfl, (nameExists_congr hsrc_eq).mpr hwc⟩

/-- A CNAME or ANY query for `foo.w.ex.` in a zone of `zone` whose only
wildcard is the CNAME `wc` at `*.w.ex.`, answered NOERROR (AA) with `wc`
alone, `foo.w.ex.` as its owner, meets `ZoneAnswerComplete` and
`ZoneWildcardRules`, whatever `wc`'s target holds. -/
theorem wc_stop {conf : List RR} {wc : RR} {qt : Fin (2 ^ 16)}
    (hzs : ZoneStructure zone 1 conf) (hqt : qt.val = RRType.cname ∨ qt.val = RRType.any)
    (hstar : ∀ w ∈ conf, Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN)
    (honly : ∀ a ∈ conf, Name.Equiv a.name wcCnameOwnerN → a = wc)
    (hnone : ∀ a ∈ conf, ¬ Name.Equiv a.name wcQueryN)
    (hnd : ∀ d ∈ conf, d.type.val ≠ 39)
    (hne : ¬ zone.NameExists 1 conf wcQueryN)
    (hpar : zone.NameExists 1 conf (wcQueryN.drop 1)) (hwcx : zone.NameExists 1 conf wcCnameOwnerN) :
    ZoneAnswerComplete zone 1 conf ⟨hdr 220 false 0 false false 0, [⟨wcQueryN, qt, 1⟩], [], [], []⟩
        ⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 conf ⟨hdr 220 false 0 false false 0, [⟨wcQueryN, qt, 1⟩], [], [], []⟩
        ⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ := by
  have hrc : (⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ :
      Message).rcode = Rcode.noError := rfl
  have hnx : (⟨hdr 220 true 0 true false 0, [⟨wcQueryN, qt, 1⟩], [{ wc with name := wcQueryN }], [], []⟩ :
      Message).rcode ≠ Rcode.nxDomain := by rw [hrc]; decide
  constructor
  · refine ⟨hzs, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => hnx, ?_, ?_,
      fun _ qn hqn _ _ _ _ hb => by simp at hqn; subst hqn; exact absurd hb.1 (not_beside_of hqt)⟩
    · intro _ qn hqn _ h1 h2 _ _ _ _ _ _ _ _
      simp at hqn; subst hqn
      rcases hqt with h | h
      · exact absurd h h1
      · exact absurd h h2
    · intro _ qn hqn _ n han _ _ a ha _ hanm _
      simp at hqn; subst hqn
      exact absurd (hanm.trans (answerName_noFollow hqt han)) (hnone a ha)
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_noFollow hqt han
    refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd), fun _ _ => ⟨fun _ => hnx,
      ?_, fun _ _ _ hb => absurd hb.1 (not_beside_of hqt), fun _ _ h => absurd h hnx,
      fun hno => absurd ⟨_, wc_src_of heq hne hpar hwcx⟩ hno⟩,
      fun hex => absurd ((nameExists_congr heq).mp hex) hne⟩
    intro src hsrc _ a ha _ hanm _ _
    have hae := honly a ha (hanm.trans (wc_src_equiv hstar heq hsrc))
    subst hae
    exact ⟨_, List.mem_singleton_self _, ⟨⟨heq.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

@[simp] def wcCnameGoneRR : RR := ⟨wcCnameOwnerN, 5, 1, 300, .cname goneN⟩
@[simp] def wcGoneData : List RR := [soaRR, ns1RR, nsA, wcCnameGoneRR]
@[simp] def wcQCname : Question := ⟨wcQueryN, 5, 1⟩
@[simp] def wcQAny : Question := ⟨wcQueryN, 255, 1⟩
@[simp] def qWcCname : Message := ⟨hdr 220 false 0 false false 0, [wcQCname], [], [], []⟩
@[simp] def qWcAny : Message := ⟨hdr 220 false 0 false false 0, [wcQAny], [], [], []⟩
@[simp] def rWcGoneCnameNx : Message :=
  ⟨hdr 220 true 0 true false 3, [wcQCname], [{ wcCnameGoneRR with name := wcQueryN }], [soaSent], []⟩
@[simp] def rWcTAnyNoData : Message := ⟨hdr 220 true 0 true false 0, [wcQAny], [], [soaSent], []⟩

theorem zsWcGone : ZoneStructure zone 1 wcGoneData := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [wcGoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [wcGoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [wcGoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [wcGoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht

theorem wcGone_star : ∀ w ∈ wcGoneData,
    Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN := by
  intro w hw hmem
  simp [wcGoneData] at hw
  rcases hw with rfl | rfl | rfl | rfl
  all_goals first | rfl | (revert hmem; decide)

theorem audit_star : ∀ w ∈ auditZoneData,
    Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN := by
  intro w hw hmem
  simp [auditZoneData] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (revert hmem; decide)

theorem wcGone_only : ∀ a ∈ wcGoneData, Name.Equiv a.name wcCnameOwnerN → a = wcCnameGoneRR := by
  intro a ha h
  simp [wcGoneData] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd h (by decide)

theorem audit_only : ∀ a ∈ auditZoneData, Name.Equiv a.name wcCnameOwnerN → a = wcCnameRR := by
  intro a ha h
  simp [auditZoneData] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact absurd h (by decide)

/-- Q1 positive at a wildcard owner: CNAME and ANY queries for `foo.w.ex.`,
which `*.w.ex. CNAME gone.ex.` covers (`gone.ex.` does not exist), and
CNAME and ANY queries for `foo.w.ex.` with `*.w.ex. CNAME t.ex.` (`t.ex.`
holds an A RR), each answered NOERROR with the CNAME owned by `foo.w.ex.`
alone, meet `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem q1_pos_wildcard_cname_any_stop :
    (ZoneAnswerComplete zone 1 wcGoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 wcGoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩) ∧
    (ZoneAnswerComplete zone 1 wcGoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 wcGoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameGoneRR with name := wcQueryN }], [], []⟩) ∧
    (ZoneAnswerComplete zone 1 auditZoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 auditZoneData qWcCname
        ⟨hdr 220 true 0 true false 0, [wcQCname], [{ wcCnameRR with name := wcQueryN }], [], []⟩) ∧
    (ZoneAnswerComplete zone 1 auditZoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameRR with name := wcQueryN }], [], []⟩ ∧
      ZoneWildcardRules zone 1 auditZoneData qWcAny
        ⟨hdr 220 true 0 true false 0, [wcQAny], [{ wcCnameRR with name := wcQueryN }], [], []⟩) := by
  have hg1 : ∀ a ∈ wcGoneData, ¬ Name.Equiv a.name wcQueryN := by decide
  have hg2 : ∀ d ∈ wcGoneData, d.type.val ≠ 39 := by decide
  have ha1 : ∀ a ∈ auditZoneData, ¬ Name.Equiv a.name wcQueryN := by decide
  have ha2 : ∀ d ∈ auditZoneData, d.type.val ≠ 39 := by decide
  refine ⟨wc_stop zsWcGone (Or.inl rfl) wcGone_star wcGone_only hg1 hg2 (by decide) (by decide) (by decide),
    wc_stop zsWcGone (Or.inr rfl) wcGone_star wcGone_only hg1 hg2 (by decide) (by decide) (by decide),
    wc_stop auditZoneStructure (Or.inl rfl) audit_star audit_only ha1 ha2 (by decide) (by decide) (by decide),
    wc_stop auditZoneStructure (Or.inr rfl) audit_star audit_only ha1 ha2 (by decide) (by decide) (by decide)⟩

/-- Q1 negative at a wildcard owner: NXDOMAIN to the CNAME query for
`foo.w.ex.` under `*.w.ex. CNAME gone.ex.` (the wildcard covers the name, and
QTYPE CNAME takes the CNAME itself), and NODATA to the ANY query for
`foo.w.ex.` under `*.w.ex. CNAME t.ex.` (leaving out the synthesized CNAME
the QTYPE selects), fail `ZoneWildcardRules`. -/
theorem q1_neg_wildcard_cname_nx_any_nodata :
    ¬ ZoneWildcardRules zone 1 wcGoneData qWcCname rWcGoneCnameNx ∧
    ¬ ZoneWildcardRules zone 1 auditZoneData qWcAny rWcTAnyNoData := by
  constructor
  · intro h
    have hnd : ¬ zone.DnameMatch 1 wcGoneData wcQueryN := by
      rintro ⟨d, hd, -, ht, -⟩
      simp [wcGoneData] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp at ht
    exact ((h wcQCname (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) hnd).1
      ⟨_, wc_src_of rfl (by decide) (by decide) (by decide), Or.inl rfl⟩ (by decide)
  · intro h
    have hnd : ¬ zone.DnameMatch 1 auditZoneData wcQueryN := by
      rintro ⟨d, hd, -, ht, -⟩
      simp [auditZoneData] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    obtain ⟨x, hx, -⟩ := ((h wcQAny (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1
      (by decide) hnd).2.1 _ (wc_src_of rfl (by decide) (by decide) (by decide)) rfl wcCnameRR (by simp) rfl
      (by decide) (Or.inr rfl) (fun _ hb => absurd hb.1 (by decide))
    cases hx

theorem wireLength_canon : ∀ n : Name, Name.wireLength (Name.canon n) = Name.wireLength n
  | [] => rfl
  | l :: ls => by
    show (Label.canon l).length + 1 + Name.wireLength (Name.canon ls) = l.length + 1 + Name.wireLength ls
    rw [wireLength_canon ls]; simp [Label.canon]

theorem wireLength_congr {a b : Name} (h : Name.Equiv a b) : Name.wireLength a = Name.wireLength b := by
  rw [← wireLength_canon a, ← wireLength_canon b]; exact congrArg _ h

/-- Whether a substitution overflows does not depend on the case of the
name. -/
theorem dnameSubstitute_yx_congr {a b : Name} (o t : Name) (h : Name.Equiv a b) :
    a.dnameSubstitute o t = .yxdomain ↔ b.dnameSubstitute o t = .yxdomain := by
  have hc : a.map Label.canon = b.map Label.canon := h
  have hlen : a.length = b.length := by
    have := congrArg List.length hc; simpa using this
  have hdrop : ∀ k, Name.canon (a.drop k) = Name.canon (b.drop k) := fun k => by
    unfold Name.canon; rw [List.map_drop, List.map_drop, hc]
  have hwl : ∀ k, Name.wireLength (a.take k ++ t) = Name.wireLength (b.take k ++ t) := fun k => by
    apply wireLength_congr
    show Name.canon (a.take k ++ t) = Name.canon (b.take k ++ t)
    unfold Name.canon; rw [List.map_append, List.map_append, List.map_take, List.map_take, hc]
  rw [Name.dnameSubstitute_overflow, Name.dnameSubstitute_overflow]
  unfold Name.dnameReplacement
  simp only [hlen, hdrop]
  split
  · constructor
    · rintro ⟨x, hx, hl⟩; simp only [Option.some.injEq] at hx; subst hx
      exact ⟨_, rfl, by rw [← hwl]; exact hl⟩
    · rintro ⟨x, hx, hl⟩; simp only [Option.some.injEq] at hx; subst hx
      exact ⟨_, rfl, by rw [hwl]; exact hl⟩
  · simp

/-- A name of 255 octets: three labels of 63 octets and one of 61. -/
@[simp] def longN : Name :=
  nm ["aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"]
/-- `t.ex. DNAME` the long name. -/
@[simp] def dname2RR : RR := ⟨targetN, 39, 1, 300, .fields [] [longN] []⟩
@[simp] def yxZoneData : List RR := [soaRR, ns1RR, nsA, dnameRR, dname2RR]
/-- YXDOMAIN to `a.d.ex. A`: the DNAME `d.ex.`, the CNAME it gives
`a.d.ex. -> a.t.ex.`, and the DNAME `t.ex.` whose substitution of `a.t.ex.`
overflows. -/
@[simp] def rDnameYx2 : Message :=
  ⟨hdr 103 true 0 true false 6, [dnameQ], [dnameRR, dnameSynthCname, dname2RR], [], []⟩
/-- YXDOMAIN to `a.d.ex. A` with the redirect `a.d.ex. -> a.t.ex.` and no
DNAME that overflows. -/
@[simp] def rDnameYxBad : Message :=
  ⟨hdr 103 true 0 true false 6, [dnameQ], [dnameRR, dnameSynthCname, dnameTargetA], [], []⟩

theorem answerName_dnameYx2 : ∀ n, AnswerName dnameQ rDnameYx2.answer 1 n →
    Name.Equiv n dnameSubN ∨ Name.Equiv n dnameSynthTargetN := by
  intro n h
  induction h with
  | question _ he => exact Or.inl he
  | cname r _ hr _ ht hrd _ =>
    simp [rDnameYx2] at hr
    rcases hr with rfl | rfl | rfl
    · simp at ht
    · cases hrd; exact Or.inr rfl
    · simp at ht
  | equiv _ _ _ he ih =>
    rcases ih with h1 | h1
    · exact Or.inl (he.symm.trans h1)
    · exact Or.inr (he.symm.trans h1)

/-- `a.d.ex.` (and every name Equiv to it) is redirected by `d.ex. DNAME
t.ex.` to a name Equiv to `a.t.ex.`. -/
theorem dname_sub_redirect {n : Name} (heq : Name.Equiv n dnameSubN) :
    n.dnameSubstitute dnameOwnerN targetN = .redirected (n.take 1 ++ targetN) ∧
      Name.Equiv dnameSynthTargetN (n.take 1 ++ targetN) := by
  have hnc : Name.canon n = Name.canon dnameSubN := heq
  have hlen : n.length = 3 := by
    have := congrArg List.length hnc; simpa [Name.canon] using this
  constructor
  · rcases n with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have hc : [Label.canon l0, Label.canon l1, Label.canon l2] = [[97], [100], [101, 120]] :=
        hnc.trans (by decide)
      simp only [List.cons.injEq] at hc
      obtain ⟨hl0, hl1, hl2, -⟩ := hc
      have hl0len : l0.length = 1 := by
        have := congrArg List.length hl0; simpa [Label.canon] using this
      have hd1 : Label.canon [100] = [100] := by decide
      have hd2 : Label.canon [101, 120] = [101, 120] := by decide
      simp [Name.dnameSubstitute, Name.dnameReplacement, dnameOwnerN, targetN, nm, asciiLabel,
        Name.wireLength, Name.canon, hl1, hl2, hd1, hd2, hl0len]
    · simp at hlen
  · have htake1 : Name.canon (n.take 1) = Name.canon (dnameSubN.take 1) := by
      unfold Name.canon; rw [List.map_take, List.map_take]; exact congrArg (List.take 1) hnc
    show Name.canon dnameSynthTargetN = Name.canon (n.take 1 ++ targetN)
    have happ : Name.canon (n.take 1 ++ targetN) = Name.canon (n.take 1) ++ Name.canon targetN :=
      List.map_append ..
    rw [happ, htake1]; decide

/-- Q-yx positive: `a.d.ex. A` in the zone with `d.ex. DNAME t.ex.` and
`t.ex. DNAME` a 255-octet name: YXDOMAIN with both DNAMEs and the CNAME
`a.d.ex. -> a.t.ex.` meets `ZoneWildcardRules`. -/
theorem qyx_pos_two_hop : ZoneWildcardRules zone 1 yxZoneData qDname rDnameYx2 := by
  have hyx : dnameSynthTargetN.dnameSubstitute targetN longN = .yxdomain := by decide
  have hreach : AnswerName dnameQ rDnameYx2.answer 1 dnameSynthTargetN :=
    .cname dnameSynthCname dnameSynthTargetN (by simp) rfl rfl rfl (.question _ rfl) (by decide) (by decide)
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  rcases answerName_dnameYx2 n han with heq | heq
  · have hdm : zone.DnameMatch 1 yxZoneData n := by
      refine ⟨dnameRR, by simp, rfl, rfl, by decide, ?_, ?_⟩
      · unfold Name.AtOrBelow; rw [show Name.canon n = Name.canon dnameSubN from heq]; decide
      · intro h; exact absurd (heq.symm.trans h) (by decide)
    refine ⟨?_, fun _ hnd => absurd hdm hnd, fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    intro _ d hd _ hdt _ hnb _ tgt htg
    simp [yxZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hdt
    · simp at htg; subst htg
      obtain ⟨hsub, hn'eq⟩ := dname_sub_redirect heq
      change (n.dnameSubstitute dnameOwnerN targetN = .yxdomain → _) ∧
        (∀ n', n.dnameSubstitute dnameOwnerN targetN = .redirected n' → _)
      rw [hsub]
      refine ⟨(fun h => by cases h), fun n' hn' => ?_⟩
      cases hn'
      refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, dname2RR, by simp, rfl, rfl, dnameSynthTargetN, hreach, by decide,
          by decide, longN, rfl, hyx⟩)), rfl, ⟨dnameRR, by simp, sameRR_refl _⟩,
        ⟨dnameSynthCname, by simp, heq.symm, ⟨rfl, rfl, rfl, targetN, dnameSynthTargetN, rfl, rfl,
          dnameSynthTargetN, by decide, rfl⟩, rfl⟩⟩
    · exfalso
      have : Name.AtOrBelow dnameSubN targetN := by
        unfold Name.AtOrBelow at hnb ⊢; rw [← show Name.canon n = Name.canon dnameSubN from heq]; exact hnb
      revert this; decide
  · have hdm : zone.DnameMatch 1 yxZoneData n := by
      refine ⟨dname2RR, by simp, rfl, rfl, by decide, ?_, ?_⟩
      · unfold Name.AtOrBelow; rw [show Name.canon n = Name.canon dnameSynthTargetN from heq]; decide
      · intro h; exact absurd (heq.symm.trans h) (by decide)
    refine ⟨?_, fun _ hnd => absurd hdm hnd, fun hex => absurd ((nameExists_congr heq).mp hex) (by decide)⟩
    intro _ d hd _ hdt _ hnb _ tgt htg
    simp [yxZoneData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp at hdt
    · exfalso
      have : Name.AtOrBelow dnameSynthTargetN dnameOwnerN := by
        unfold Name.AtOrBelow at hnb ⊢; rw [← show Name.canon n = Name.canon dnameSynthTargetN from heq]
        exact hnb
      revert this; decide
    · simp at htg; subst htg
      have hyxn : n.dnameSubstitute targetN longN = .yxdomain :=
        (dnameSubstitute_yx_congr targetN longN heq).mpr hyx
      refine ⟨fun _ => ⟨rfl, rfl, dname2RR, by simp, sameRR_refl _⟩, fun n' hn' => ?_⟩
      exact absurd (hyxn.symm.trans hn') (by simp)

/-- Q-yx negative: YXDOMAIN to `a.d.ex. A` in the zone with only `d.ex.
DNAME t.ex.`, whose redirect of `a.d.ex.` does not overflow, fails
`ZoneWildcardRules`, though the answer holds the DNAME, the synthesized CNAME
and `a.t.ex.`'s A RR. -/
theorem qyx_neg_unjustified : ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameYxBad := by
  intro h
  obtain ⟨hsub, -⟩ := dname_sub_redirect (n := dnameSubN) rfl
  have h1 := ((h dnameQ (by simp) rfl dnameSubN (.question _ rfl) (by decide)).1 (by decide)
    dnameRR (by simp) rfl rfl (by decide) (by decide) (by decide) targetN rfl).2 _ hsub
  rcases h1.1 with hr | hr | ⟨-, d2, hd2, ht2, -, n2, han2, hb2, -, t2, hr2, hy2⟩ | ⟨hr, -⟩
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  rotate_left
  · exact absurd hr (by decide)
  · simp [rDnameYxBad] at hd2
    rcases hd2 with rfl | rfl | rfl <;> simp at ht2
    simp at hr2; subst hr2
    have hreach : ∀ n, AnswerName dnameQ rDnameYxBad.answer 1 n →
        Name.Equiv n dnameSubN ∨ Name.Equiv n dnameSynthTargetN := answerName_dname
    rcases hreach n2 han2 with heq | heq
    · have := (dnameSubstitute_yx_congr dnameOwnerN targetN heq).mp hy2
      revert this; decide
    · have : Name.AtOrBelow dnameSynthTargetN dnameOwnerN := by
        unfold Name.AtOrBelow at hb2 ⊢; rw [← show Name.canon n2 = Name.canon dnameSynthTargetN from heq]
        exact hb2
      revert this; decide

end Dns.AuditWitnesses

end

section

/-!
# Claude Audit-3 Counterexample Witnesses (DNS)

Machine-checked witnesses under the exact theorem names from
`audit-claude-dhcp-dns-cx/{resp,res,wire}-*.lean`, verifying every fixed DNS
spec rule (`N1`–`N18`) in `rfc/dns`.

Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/

namespace Dns.AuditClaudeWitnesses

open Dns Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode Dns.AuditWitnesses

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

/-! ## `resp-1.lean` (N1): NXDOMAIN after an in-zone CNAME to an absent target -/

theorem gone_absent : ¬ zone.NameExists 1 zdataGone goneN := by decide

theorem rejected_by_zoneAnswerComplete :
    ZoneAnswerComplete zone 1 zdataGone qAn rAnNx ∧
    ¬ ZoneAnswerComplete zone 1 zdataGone qAn { rAnNx with answer := [] } := by
  refine ⟨n1_pos_cname_nxdomain.1, fun h => ?_⟩
  obtain ⟨x, hx, -⟩ := h.2.2.2.1 (Or.inr rfl) anQ (by simp) (Or.inl rfl) (by decide) (by decide)
    anN (.question _ rfl) (by decide) anCnameGone (by simp) rfl rfl rfl (fun hb => absurd hb.1 (by decide))
  cases hx

theorem rejected_by_zoneWildcardRules :
    ZoneWildcardRules zone 1 zdataGone qAn rAnNx ∧
    ¬ ZoneWildcardRules zone 1 zdataGone qAn rAnNoErr :=
  ⟨n1_pos_cname_nxdomain.2, n1_neg_cname_absent_noerr⟩

theorem soa_required : AuthorityRequired qAn rAnNx soaSent :=
  Or.inl ⟨Or.inl (by decide), Or.inl (by decide)⟩

/-! ## `resp-2.lean` (N2): DNAME redirection enforces DNAME/CNAME and forbids NXDOMAIN/NODATA -/

theorem dnameZoneStructure : ZoneStructure zone 1 dnameZoneData := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [dnameZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [dnameZoneData] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [dnameZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [dnameZoneData] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem dname_match : zone.DnameMatch 1 dnameZoneData dnameSubN :=
  ⟨dnameRR, by simp, rfl, rfl, by decide, by decide, by decide⟩

theorem nx_accepted : ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNx :=
  n2_neg_dname_nx_and_nodata.1

theorem nodata_accepted : ¬ ZoneWildcardRules zone 1 dnameZoneData qDname rDnameNoData :=
  n2_neg_dname_nx_and_nodata.2

theorem no_dname_no_cname :
    (∀ x ∈ rDnameNx.answer, x.type.val ≠ 39 ∧ x.type.val ≠ 5) ∧ rDnameNx.rcode = 3 := by
  decide

/-! ## `resp-3.lean` (N4): Alias NODATA omitting CNAME is rejected by `ZoneAnswerComplete` -/

theorem zs : ZoneStructure zone 1 zdataAlias := zsAlias

theorem alias_nodata_accepted :
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnNoData ∧
    ¬ ZoneAnswerComplete zone 1 zdataAlias qAn rAnCnameOnly :=
  n4_neg_alias_nodata

theorem cname_missing : anCnameWww ∈ zdataAlias ∧ anCnameWww ∉ rAnNoData.answer := by decide

/-! ## `resp-4.lean` (N3): `ServedOk` rejects lying empty NOERROR and STATUS NOERROR -/

theorem dec_rLie : decode (b rLie) = .ok rLie := of_okIs (by decide +kernel)
theorem lit_rLie : rLie.literalSpelling (b rLie) = true := by decide +kernel
theorem sr_rLie : SenderRules rLie := by sender_rules
theorem enc_rLie : Encodes rLie (b rLie) := ⟨⟨rLie, dec_rLie, rfl⟩, lit_rLie, sr_rLie⟩
theorem rt_rLie : ResponseTo q7 rLie := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rLie⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

theorem dec_rStatus : decode (b rStatus) = .ok rStatus := of_okIs (by decide +kernel)
theorem lit_rStatus : rStatus.literalSpelling (b rStatus) = true := by decide +kernel
theorem sr_rStatus : SenderRules rStatus := by sender_rules
theorem enc_rStatus : Encodes rStatus (b rStatus) := ⟨⟨rStatus, dec_rStatus, rfl⟩, lit_rStatus, sr_rStatus⟩
theorem rt_rStatus : ResponseTo q8 rStatus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_rStatus⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

theorem served_lie : ¬ ServedOk responder sLie := n3_neg_lie_and_status.1
theorem served_status : ¬ ServedOk responder sStatus := n3_neg_lie_and_status.2

theorem lie_breaks_zone_rules :
    ¬ ZoneAnswerComplete zone 1 configured q7 rLie ∧ ¬ NotImpResponse q8 rStatus := by
  constructor
  · intro h
    obtain ⟨x, hx, -⟩ := h.2.2.2.2.1 rfl wwwQ (by simp) (Or.inl rfl) wwwN (.question _ rfl) (by decide)
      (Or.inr (Or.inr (by decide))) wwwA (by simp) rfl rfl (Or.inl rfl)
    cases hx
  · intro h
    exact absurd (h.2.2 (fun ⟨o, ho, _⟩ => by simp at ho)) (by decide)

/-! ## `resp-5.lean` (N5): Parent DS at a zone cut is usable with AA=1; delegation NS with AA=1 is rejected -/

private def nsSubNCoreEx : Name := nm ["ns", "sub", "ex"]
private def subNs : RR := ⟨cutSubZ, 2, 1, 3600, .ns nsSubNCoreEx⟩
private def cutZdata : List RR := [soaRR, ns1RR, nsA, subNs, subDs]

theorem ds_usable : CutDataUsable cutZone cutZdata subDs :=
  Or.inl ⟨cutSubZ, by simp, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

theorem aa_forbidden :
    AaOnlyForServedZones [(cutZone, 1)] rDs ∧
    ¬ AaOnlyForServedZones [(cutZone, 1)] rSubNsAa :=
  ⟨n5_pos_parent_cut_ds, n5_neg_parent_cut_ns⟩

/-! ## `resp-6.lean` (N6, N15, N16): `ClientSessionIdle`, `StandardQuestionError`, `NonEdnsServedOk` -/

theorem clientSessionIdle_literal :
    ¬ ClientSessionIdle [q7] [] ∧ ¬ ClientSessionIdle [] [q7] := by
  simp [ClientSessionIdle]

theorem standardQuestionError_trivial : ¬ StandardQuestionError qMultiNoEdns rMultiNoErr := by
  intro h
  have hfe := h (by decide)
  exact absurd hfe (by decide)

theorem nonEdns_silent_on_overflow :
    ¬ NonEdnsServedOk Roles.plainResponder ⟨.udp, other, Roles.server3, b qMultiNoEdns, none, false⟩ :=
  n6_neg_nonEdns_silent

/-! ## `res-1.lean` (N7): `LookupOk` rejects one-shot give-up -/

theorem one_shot_lookup_ok : ¬ LookupOk requestor (Liveness.finish Liveness.deadPrefix) :=
  n7_neg_one_shot_and_fast_retry.1

/-! ## `res-2.lean` (N9): Future-dated failure cache entries are rejected -/

theorem failure_cached_for_a_million_seconds :
    ¬ longFail.Applies 0 wwwQ server2.addr ∧
    ¬ FailureCacheAdmit 0 longFail ∧
    ¬ ServerFailureCacheUpdate 0 [] [longFail] ∧
    ¬ DeadServerCacheUpdate (fun _ => False) 0 [] [longFail] :=
  ⟨n9_neg_future_cached.1, n9_neg_future_cached.2.1, n9_neg_future_cached.2.2,
    fun h => absurd (h.2.1 longFail (by simp)).1 (by decide)⟩

/-! ## `res-3.lean` (N15): `TemporaryFailureNotAbsence` and `RetryExhaustionOk` rejections -/

theorem tfna_closed :
    ¬ TemporaryFailureNotAbsence none .dataNotFound ∧
    ¬ TemporaryFailureNotAbsence none .nameError :=
  ⟨fun h => (h rfl).2 rfl, fun h => (h rfl).1 rfl⟩

private def lim42 : RequestLimits := ⟨4, 2, by decide, by decide⟩

theorem retryExhaustion_is_just_stopped :
    ¬ RetryExhaustionOk lim42 4 2 false false false ∧
    ¬ RetryExhaustionOk lim42 4 2 false true true ∧
    ¬ RetryExhaustionOk lim42 5 2 false false true :=
  ⟨fun h => absurd (h.2.2 rfl (Or.inl rfl)).2 (by decide),
    fun h => absurd (h.2.2 rfl (Or.inl rfl)).1 (by decide),
    fun h => absurd h.1 (by decide)⟩

/-! ## `res-4.lean` (N14): `ResolverResponseMatches` and `ResponseMatches` reject mismatches -/

theorem udp_conjunct_engine_free :
    (∀ a b c d q r, q.question.length = 1 → r.question = [] → ¬ ResolverResponseMatches a b c d q r) ∧
    ¬ ResolverResponseMatches (client 40000) server server (client 40000) q1
      { r1 with question := [nxQ] } := by
  constructor
  · intro a b c d q r hq1 hr0 h
    obtain ⟨-, -, -, -, -, -, hp⟩ := h
    rw [hr0] at hp
    match hq : q.question, hp with
    | [], _ => simp [hq] at hq1
    | _ :: _, hp' => exact hp'
  · intro h
    exact absurd h.2.2.2.2.2.2 (by decide)

theorem tcp_conjunct_engine_free :
    ¬ ResponseMatches q1 { r1 with header := { r1.header with qr := false } } ∧
    ¬ ResponseMatches q1 { r1 with question := [nxQ] } := by
  constructor
  · intro h; exact absurd h.1 (by decide)
  · intro h; exact absurd (h.2.2 (by decide)) (by decide)

/-! ## `res-5.lean` (N8): Referral is not `.dataNotFound` and forces `.temporaryFailure` -/

theorem decT_rRef : decodeWith true (b rRef) = .ok rRef := of_okIs (by decide +kernel)

theorem referral_not_nodata (n : Name) (t : Fin (2 ^ 16)) : ¬ Denies q7 rRef n 1 (.noData t) := by
  rintro ⟨-, -, hsoa, -⟩
  rcases hsoa with ⟨s, hs, hst, -⟩ | hns
  · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
  · exact hns ⟨refNs, by simp, rfl, rfl⟩

theorem referral_forces_dataNotFound :
    (∀ res : Dns.Resolver.Result, GeneralLookupResultRecommended wwwQ rRef res ↔ res = .temporaryFailure) ∧
    ¬ GeneralLookupResultRecommended wwwQ rRef .dataNotFound := by
  refine ⟨fun res => ⟨fun h => ?_, fun h => ?_⟩, n8_neg_referral_not_dataNotFound.1⟩
  · refine ((h.2.2 rfl).2 (fun ⟨a, ha, _⟩ => by cases ha)).2 ?_
    rintro ⟨n, -, -, hsoa, -⟩
    rcases hsoa with ⟨s, hs, hst, -⟩ | hns
    · simp [rRef] at hs; subst hs; exact absurd hst (by decide)
    · exact hns ⟨refNs, by simp, rfl, rfl⟩
  · subst h
    exact n8_pos_referral_temp_fail_and_nodata.1

theorem tab_lRef : ∀ i < 2, ∀ j < 2,
    answersB true lRef i j = if i = 1 ∧ j = 0 then some (q7, rRef) else none := by
  decide +kernel

theorem lookup_referral_dataNotFound : ¬ LookupOk requestor lRef :=
  n8_neg_referral_not_dataNotFound.2

/-! ## `res-6.lean` (N11): Fixed source port 53 fails `UnpredictableQueryIdentity` -/

theorem fixed_port_is_unpredictable :
    ¬ UnpredictableQueryIdentity (History := Unit) (fun _ => False) fixedPortWeight :=
  n11_neg_fixed_port

/-! ## `res-7.lean` (N12): `NegativeCacheServes` rejects decremented TTL 0 -/

theorem negServes_ttl_zero :
    ¬ NegativeCacheServes 1100 [n1] n1 q11 r11z ∧
    n1.soa.ttl - (1100 - n1.cached) = 210 :=
  ⟨n12_neg_ttl_zero, by decide⟩

/-! ## `res-8.lean` (N10): `AnyTransmissionUsableRecommended` agrees with RFC 5452 §9.1 -/

theorem recommended_contradicts_5452 :
    (AnyTransmissionUsableRecommended [(client 40000, server, q1)] other (client 40000) r1 false ∧
     ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 false) ∧
    ¬ ResolverResponseValid false (client 40000) server other (client 40000) q1 r1 true ∧
    ¬ AnyTransmissionUsableRecommended [(client 40000, server, q1)] server (client 40000) r1 false := by
  refine ⟨n10_pos_compatible_with_5452.1, fun h => ?_, n10_neg_rejects_valid_match⟩
  rcases h rfl with h1 | h1
  · cases h1
  · exact absurd h1 (by unfold ResolverResponseMatches; decide)

/-! ## `wire-1.lean` (N18): NSEC TKEY (249) bit rejected by `typeBitmapsNoPseudo` and `RDataOnLoad` -/

private def tsigBitmap : Bytes := [0, 32] ++ List.replicate 31 0 ++ [0x20]
private def respTkey : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecTkey], [], []⟩

theorem tkey_passes_tsig_fails :
    typeBitmapsNoPseudo tkeyBitmap = false ∧ typeBitmapsNoPseudo tsigBitmap = false := by
  decide +kernel

theorem decode_nsec_tkey : decode (b respTkey) = .ok respTkey := of_okIs (by decide +kernel)

theorem senderRules_nsec_tkey : SenderRules respTkey ∧ ¬ RDataOnLoad nsecTkey := by
  refine ⟨?_, n18_neg_tkey_rejected.2⟩
  refine ⟨by decide, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    tail_of_dropLast _ _ (by decide), by decide⟩
  all_goals simp +decide [respTkey, nsecTkey, Message.records, Message.additionalRRs, Message.opt?]

theorem encodes_nsec_tkey : Encodes respTkey (b respTkey) ∧ ¬ RDataOnLoad nsecTkey :=
  ⟨encodes_of decode_nsec_tkey (by decide +kernel) senderRules_nsec_tkey.1,
   n18_neg_tkey_rejected.2⟩

/-! ## `wire-2.lean` (N17): Relaying upstream CAA/NSEC passes `ResponseTo`; provisioning fails `RDataOnLoad` -/

theorem decode_upstream : decode (b upstreamRelay) = .ok upstreamRelay := of_okIs (by decide +kernel)

theorem relay_forbidden :
    ResponseTo q7 upstreamRelay ∧ ¬ RDataOnLoad caaRes ∧ ¬ RDataOnLoad nsecOpt :=
  ⟨n17_pos_relay_upstream_caa_nsec, n17_neg_load_bad_caa_nsec.1, n17_neg_load_bad_caa_nsec.2⟩

theorem relay_nsec_forbidden :
    ResponseTo q7 ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt], [], []⟩ ∧
    ¬ RDataOnLoad nsecOpt := by
  refine ⟨?_, n17_neg_load_bad_caa_nsec.2⟩
  have hsr : SenderRules ⟨hdr 7 true 0 true false 0, [wwwQ], [nsecOpt], [], []⟩ := by
    refine ⟨by decide, Or.inl (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      tail_of_dropLast _ _ (by decide), by decide⟩
    all_goals simp +decide [nsecOpt, Message.records, Message.additionalRRs, Message.opt?]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsr⟩ <;>
    simp +decide [nsecOpt, ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

/-! ## `wire-3.lean` (N14, N15): `Message.rcode < 4096`, `StandardQuestionError`, `ResolverResponseMatches`, `ResponseMatches` -/

theorem rcode_lt (r : Message) : r.rcode < 4096 := by
  unfold Message.rcode
  have h1 := r.header.rcode.isLt
  split
  · rename_i o _
    have h2 := o.extendedRcode.isLt
    simp at h1 h2
    omega
  · simp at h1; omega

theorem overflow_conclusion_vacuous : ¬ StandardQuestionError qMultiNoEdns rMultiNoErr :=
  standardQuestionError_trivial

theorem udp_branch_fixed :
    (∀ a b c d q r, q.question.length = 1 → r.question = [] → ¬ ResolverResponseMatches a b c d q r) ∧
    ¬ ResolverResponseMatches (client 40000) server server (client 40000) q1
      { r1 with header := { r1.header with id := 999 } } :=
  ⟨udp_conjunct_engine_free.1, fun h => absurd h.2.2.2.2.2.1 (by decide)⟩

theorem tcp_branch_fixed :
    ¬ ResponseMatches q1 { r1 with header := { r1.header with id := 999 } } ∧
    ¬ ResponseMatches q1 { r1 with question := [nxQ] } :=
  ⟨fun h => absurd h.2.1 (by decide), tcp_conjunct_engine_free.2⟩

end Dns.AuditClaudeWitnesses

end

section

/-!
# Witnesses for the retransmission backoff clause of `LookupOk`

RFC 1035 4.2.1 and RFC 1123 6.1.3.3 (5) bound the interval of a
retransmission: a query sent again to a server that has not replied. RFC 6891
6.2.2 lets a requestor that learns the server lacks EDNS "issue queries
without an OPT record"; that query follows the server's reply and retries
nothing. The clause of `LookupOk` (and of `Liveness.PrefixOk`) applies the
backoff to consecutive UDP transmissions to one server with no reply from that
server between them (`Lookup.RepliedBetween`).

* `fallback`: an EDNS query, the server's FORMERR without OPT 40 ms later, and
  the query without OPT at once. The clause accepts it; the clause as it was
  before (every pair of consecutive UDP sends to one server) rejects it.
* `resend`: the same query sent again to the same server 40 ms later with no
  reply between. The clause rejects it.
-/

namespace Dns.BackoffWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

set_option maxRecDepth 100000

/-- The backoff clause of `LookupOk` and `Liveness.PrefixOk`. -/
def BackoffClause (p : Requestor) (l : Lookup) : Prop :=
  ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1

/-- The clause as it was: every pair of consecutive UDP sends to one server. -/
def OldBackoffClause (p : Requestor) (l : Lookup) : Prop :=
  ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 → p.backoff k ≤ t2 - t1

/-- `BackoffClause` is the clause `LookupOk` states. -/
theorem lookupOk_backoff {p : Requestor} {l : Lookup} (h : LookupOk p l) : BackoffClause p l :=
  h.2.2.2.2.2.1

/-- An EDNS query for `www.ex. A`. -/
@[simp] def qE : Message := ⟨hdr 20 false 0 false false 0, [wwwQ], [], [], [edns 1232]⟩
/-- FORMERR without OPT: the server lacks EDNS (RFC 6891 7). -/
@[simp] def rF : Message := ⟨hdr 20 true 0 false false 1, [wwwQ], [], [], []⟩
/-- The query again without OPT (RFC 6891 6.2.2). -/
@[simp] def qC : Message := ⟨hdr 21 false 0 false false 0, [wwwQ], [], [], []⟩

/-- The EDNS query, its FORMERR 40 ms later, and the query without OPT at the
reply's time. -/
def fallback : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40004) server (b qE),
      .received 1040 .udp server (client 40004) (b rF),
      .sent 1040 .udp (client 40005) server (b qC)],
    none, none, 1040, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

/-- The query sent again 40 ms later with no reply between. -/
def resend : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server (b q9),
      .sent 1040 .udp (client 40003) server (b q9)],
    none, none, 1040, ([], []), ([], []), 0, [server, server2], none, 0, false⟩

theorem fallback_times : fallback.udpSendTimes server = [1000, 1040] := by decide +kernel
theorem fallback_at : fallback.udpSendsAt server = [0, 2] := by decide +kernel

/-- The FORMERR at position 1 came from the server and answers the EDNS query
at position 0 (RFC 5452 9.1). -/
theorem fallback_replied : fallback.RepliedBetween true server 0 2 :=
  ⟨1, by decide, by decide, ⟨1040, .udp, client 40004, b rF, rfl⟩, 0, qE, rF,
    answers_of (by decide +kernel)⟩

theorem fallback_other {dst : Endpoint} (hd : server ≠ dst) : fallback.udpSendTimes dst = [] := by
  simp only [server] at hd
  simp [fallback, Lookup.udpSendTimes, List.filterMap, hd]

/-- Positive: the query without OPT right after the FORMERR keeps the clause. -/
theorem fallback_ok : BackoffClause requestor fallback := by
  intro dst k t1 t2 h1 h2 hno
  by_cases hd : server = dst
  · subst hd
    rw [fallback_times] at h1 h2
    match k, h2 with
    | 0, _ =>
      exact absurd fallback_replied
        (hno 0 2 (by rw [fallback_at]; rfl) (by rw [fallback_at]; rfl))
    | k + 1, h2 => simp at h2
  · rw [fallback_other hd] at h1
    simp at h1

/-- The clause as it was rejects it: 40 ms is below the first backoff. -/
theorem fallback_old_rejected : ¬ OldBackoffClause requestor fallback := by
  intro h
  have := h server 0 1000 1040 (by rw [fallback_times]; rfl) (by rw [fallback_times]; rfl)
  exact absurd this (by decide)

theorem resend_times : resend.udpSendTimes server = [1000, 1040] := by decide +kernel
/-- Negative: sending again 40 ms later with no reply between breaks the
clause. -/
theorem resend_rejected : ¬ BackoffClause requestor resend := by
  intro h
  have := h server 0 1000 1040 (by rw [resend_times]; rfl) (by rw [resend_times]; rfl)
    (fun _ _ _ _ ⟨_, _, _, ⟨_, _, _, _, hi⟩, _⟩ => by
      have := List.mem_of_getElem? hi
      simp [resend] at this)
  exact absurd this (by decide)

end Dns.BackoffWitnesses

end

section

/-!
# Witnesses for the resolver rules on CNAME loops and query sources

Each rule has a positive witness (a concrete result or source the rule
allows, on the rule's own branch) and a negative witness (a concrete result
or source aimed at the rule's requirement, which the rule refuses):

* a CNAME loop in the answer is not handed to the application as data
  (`ResolverCnameLoopSignalledRecommended`, RFC 1034 3.6.2);
* a query leaves from the source address the IP layer selects for its
  server (`QuerySourceSelected`, RFC 6724 5 rule 2, RFC 1122 3.3.4.3).
-/

namespace Dns.ClientWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

@[simp] def qN : Name := nm ["q", "ex"]
@[simp] def bN : Name := nm ["b", "ex"]
@[simp] def loopQ : Question := ⟨qN, 1, 1⟩
@[simp] def qToB : RR := ⟨qN, 5, 1, 60, .cname bN⟩
@[simp] def bToQ : RR := ⟨bN, 5, 1, 60, .cname qN⟩
@[simp] def bA : RR := ⟨bN, 1, 1, 60, .a 0x05060708⟩

/-- A reply whose answer holds the loop q → b → q and an address at b. -/
@[simp] def loopReply : Message := ⟨hdr 30 true 0 false false 0, [loopQ], [qToB, bToQ, bA], [], []⟩

/-- The answer of `loopReply` holds a CNAME loop from the question. -/
theorem loop_in : CnameLoopIn loopQ loopReply.answer := by
  refine ⟨[qToB], bToQ, qN, ?_, ?_, rfl, ⟨qToB, by simp, rfl⟩⟩
  · intro r hr
    simp at hr
    rcases hr with rfl | rfl <;> simp
  · simp only [List.cons_append, List.nil_append, CnameChainFrom]
    exact ⟨rfl, rfl, rfl, bN, rfl, rfl, rfl, rfl, qN, rfl, trivial⟩

/-- The IP layer's choice for an off-link server: the global address
2001:db8::10, not the link-local fe80::1. -/
def select : Bytes → Option Bytes := fun _ =>
  some [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10]

def offLinkServer : Bytes := [0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0, 0, 0, 0, 0, 0, 0, 0, 0x88, 0x88]

end Dns.ClientWitnesses

end

section

namespace Dns.DoNothing
open Dns.Run Dns.Resolver Dns.Satisfiable
/-- A responder that sends nothing back for a query with an EDNS version it
does not implement fails `ServedOk`. -/
theorem served_needs_badVers {p : Responder} {s : Served} {q : Message}
    (hsess : ∀ c, s.on = .tcp c → s.sessionUnavailable = false)
    (hd : decodeWith p.opq s.query = .ok q) (hq : q.header.qr = false) {o : Opt}
    (ho : q.opt? = some o) (hv : o.version.val ≠ 0) (hn : s.reply = none) : ¬ ServedOk p s := by
  intro hs
  have := hs.2.1 hsess q hd hq ⟨o, ho, hv⟩
  rw [hn] at this
  cases this

/-- A lookup that sent a query, used no reply and returned nothing fails
`LookupOk` (RFC 1123 6.1.3.3). -/
theorem silent_lookup {p : Requestor} {l : Lookup} (hs : 0 < l.transmissions)
    (hu : l.used = none) (hr : l.result = none) : ¬ LookupOk p l := by
  intro h
  have := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs hu).1
  rw [hr] at this
  cases this

/-- The world's lookup to the dead server, returning nothing. -/
theorem silent_l5 : ¬ LookupOk requestor { l5 with result := none } :=
  silent_lookup (by decide) rfl rfl

/-- The `big.ex.` lookup that, given the truncated UDP reply, stops there
with a soft error instead of asking again over TCP. -/
def tcIgnored : Lookup :=
  ⟨bigQ, [.sent 1020 .udp (client 40002) server (b q5),
      .received 1020 .udp server (client 40002) (b r5)],
    none, some .temporaryFailure, 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

theorem tcIgnored_fails : ¬ LookupOk requestor tcIgnored := by
  intro h
  have ha : tcIgnored.Answers true 1 0 q5 r5 :=
    answers_of (by decide +kernel)
  obtain ⟨on, ⟨qs, qd, hq⟩, ht | ⟨-, -, hw⟩⟩ := h.2.2.2.2.2.2.2.2.2.1 1 0 q5 r5 ha rfl
  swap
  · exact softError_none (by decide +kernel) (by decide +kernel) rfl
      (Or.inr ⟨server2, by simp [tcIgnored], replyAt_none_of (by simp [tcIgnored])⟩) rfl rfl
      (fun t c src dst b hm => by simp [tcIgnored] at hm) hw
  have hq0 : tcIgnored.queryAt 0 = some (.udp, client 40002, server, q5) := by decide +kernel
  rw [hq0] at hq
  cases hq
  have hrq : tcIgnored.requeryLimit 1 = none := by decide +kernel
  rw [hrq] at ht
  obtain ⟨n, hn, _⟩ := (ht.2.2 rfl).2 (by decide)
  cases hn

/-- The NXDOMAIN lookup of a caching resolver that keeps its negative cache
empty. -/
def noNegativeCache : Lookup := { l2 with negative := ([], []) }

theorem noNegativeCache_fails : ¬ LookupOk requestor noNegativeCache := by
  intro h
  have ha : noNegativeCache.Answers true 1 0 q2 r2 := answers_of (by decide +kernel)
  have hn := (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 rfl 0 q2 r2 ha).2
  obtain ⟨e, he, _⟩ := hn.2.2 rfl rfl rfl nxN 1 .nameError
    ⟨by decide, nxQ, by simp, rfl, .question _ rfl, fun ⟨c, hc, _⟩ => by simp at hc⟩
    ⟨soaSent, by simp, rfl, rfl, by decide⟩ (fun _ h => by cases h)
  cases he

/-- A middlebox that passes nothing limits DNS over UDP below every size. -/
theorem blocking_middlebox (limit : Nat) : ¬ MiddleboxUdpLimit (fun _ => False) limit := by
  rintro ⟨hl, h⟩
  exact h (b q1) ⟨q1, dec_q1⟩ (Nat.le_trans (by decide +kernel) (Nat.le_of_lt hl))

end Dns.DoNothing

end

section

/-!
# Witnesses for `QueryAddressing`: the configured server port

A query goes to one of the configured servers, at the port configured for it;
53 (`serverPort`) is the default a server entry gets (RFC 1035 4.2.1, 4.2.2).

* `configured_port_ok` and `lookup_l1p`: a query to a server configured on
  port 5353 is accepted, alone and as the lookup `l1` with its server there;
* `other_port_rejected` and `l1w_rejected`: a query to that server's address
  on port 53, which is not its configured port, is rejected;
* `unconfigured_rejected`: a query to an address with no configured server is
  rejected.
-/

namespace Dns.PortWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

/-- The server of `l1`, configured on port 5353. -/
@[simp] def server5353 : Endpoint := ⟨[192, 0, 2, 1], 5353⟩

theorem configured_port_ok : QueryAddressing [server5353] server5353 :=
  List.mem_singleton_self _

theorem other_port_rejected : ¬ QueryAddressing [server5353] server := by decide

/-- A query to an address with no configured server: rejected. -/
theorem unconfigured_rejected : ¬ QueryAddressing [server5353] server2 := by decide

/-- `l1` with its server configured on port 5353, and its query and reply
there. -/
def l1p : Lookup :=
  { l1 with
    log := [.sent 1000 .udp (client 40000) server5353 (b q1),
      .received 1000 .udp server5353 (client 40000) (b r1)],
    servers := [server5353] }

theorem tab_l1p : ∀ i < 2, ∀ j < 2,
    answersB true l1p i j = if i = 1 ∧ j = 0 then some (q1, r1) else none := by decide +kernel
theorem used_l1p : l1p.usedReply true = some r1 := by decide +kernel

theorem lookup_l1p : LookupOk requestor l1p := by
  have ans : ∀ {i j q r}, l1p.Answers true i j q r → i = 1 ∧ j = 0 ∧ q = q1 ∧ r = r1 := by
    intro i j q r h
    have := answers_table (n := 2) (by decide) tab_l1p h
    split at this
    · rename_i hij
      cases this
      exact ⟨hij.1, hij.2, rfl, rfl⟩
    · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l1p, l1, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by
      by_cases h : server5353 = dst <;> simp only [server5353] at h <;>
        simp [l1p, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h),
    fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l1p] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q1 qsr_q1 rfl configured_port_ok (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i hi
    cases hi
    exact ⟨0, q1, r1, answers_of (by
      show answersB true l1p 1 0 = _
      rw [tab_l1p 1 (by decide) 0 (by decide)]; rfl)⟩
  · intro i j q r h htc
    obtain ⟨-, -, -, rfl⟩ := ans h
    cases htc
  · intro i j q r hi h
    obtain ⟨-, -, -, rfl⟩ := ans h
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl⟩
  · intro res _
    show TemporaryFailureNotAbsence (l1p.usedReply true) res
    rw [used_l1p]
    intro h
    cases h
  · intro i hi j q r h
    obtain ⟨-, -, rfl, rfl⟩ := ans h
    exact ⟨cacheUpdate_l1, negUpdate_l1⟩

/-- `l1p`'s query sent to its server's address on port 53 instead of the
configured 5353. -/
def l1w : Lookup :=
  { l1p with
    log := [.sent 1000 .udp (client 40000) server (b q1),
      .received 1000 .udp server (client 40000) (b r1)] }

theorem l1w_rejected : ¬ LookupOk requestor l1w := by
  intro h
  obtain ⟨q, -, -, -, ha, -⟩ := h.1 0 1000 .udp (client 40000) server (b q1) rfl
  exact other_port_rejected ha

end Dns.PortWitnesses

end

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
set_option maxRecDepth 100000
/-- An AXFR query for the world's zone. -/
@[simp] def qAxfr : Message := ⟨hdr 20 false 0 false false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-! ## The responder's own maximum UDP payload -/

/-- The world's server with a largest UDP payload of 1232 octets. -/
def capped : Responder := { Satisfiable.responder with udpPayload := 1232 }

/-- The forwarder's query offers 4096 octets; the capped server's channel
for it is 1232 octets. -/
theorem capped_limit : responderLimit capped .udp qf' = 1232 := by decide

theorem tr_qf'_1232 : Truncation 1232 qf' rf' (some (b rf')) rf' (b rf') :=
  truncation_whole rt_qf'_rf' (by decide) enc_rf' (by decide +kernel)

/-! ## NOTIMP for an OPCODE the responder does not implement -/

/-- A header with OPCODE 15 and QDCOUNT 1, then three octets that are no
question: they do not decode. -/
def opcode15 : Bytes := [0xab, 0xcd, 0x78, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff]

/-- NOTIMP with the header fields copied, no question and no OPT. -/
@[simp] def rNotImp : Message := ⟨hdr 0xabcd true 15 false false 4, [], [], [], []⟩

/-- A FORMERR with the same header fields. -/
@[simp] def rFormErr15 : Message := ⟨hdr 0xabcd true 15 false false 1, [], [], [], []⟩

theorem undecoded_opcode15 : ∃ err, decodeWith true opcode15 = .error err := by
  have hb : (decodeWith true opcode15).toBool = false := by decide +kernel
  cases h : decodeWith true opcode15 with
  | error e => exact ⟨e, rfl⟩
  | ok m =>
    rw [h] at hb
    cases hb

theorem sr_rNotImp : SenderRules rNotImp := by sender_rules

/-! ## AXFR: an error, or the zone's SOA first -/

/-- REFUSED to the AXFR query. -/
@[simp] def rAxfrRefused : Message := ⟨hdr 20 true 0 false false 5, [⟨exN, 252, 1⟩], [], [], []⟩

/-- NOERROR with no zone data to the AXFR query. -/
@[simp] def rAxfrEmpty : Message := ⟨hdr 20 true 0 true false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-! ## Zone transfers refused, and server failures -/

/-- The world's zone holds no `gone.ex.`, no DNAME and no wildcard. -/
theorem gone_absent : ¬ zone.NameExists 1 configured Dns.AuditWitnesses.goneN := by decide

theorem gone_no_dname : ¬ zone.DnameMatch 1 configured Dns.AuditWitnesses.goneN := by
  rintro ⟨d, hd, -, ht, -⟩
  simp [configured] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-- An AXFR query, and an A query, for `gone.ex.`. -/
@[simp] def qXfrGone : Message := ⟨hdr 21 false 0 false false 0, [⟨Dns.AuditWitnesses.goneN, 252, 1⟩], [], [], []⟩
@[simp] def qAGone : Message := ⟨hdr 22 false 0 false false 0, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩

/-- REFUSED with AA clear to the AXFR query, and to the A query. -/
@[simp] def rXfrGone : Message := ⟨hdr 21 true 0 false false 5, [⟨Dns.AuditWitnesses.goneN, 252, 1⟩], [], [], []⟩
@[simp] def rRefGone : Message := ⟨hdr 22 true 0 false false 5, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩

/-- SERVFAIL to the A query: with AA clear, and claiming authority. -/
@[simp] def rFailGone : Message := ⟨hdr 22 true 0 false false 2, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩
@[simp] def rFailAaGone : Message := ⟨hdr 22 true 0 true false 2, [⟨Dns.AuditWitnesses.goneN, 1, 1⟩], [], [], []⟩

/-- What `ResponderFullOk` asks of an error reply with no record, AA clear, to
a standard query, but the per-zone rules. -/
theorem full_of_bare {q r : Message} (hcd : CdCopied q r) (hra : r.header.ra = false)
    (haa : r.header.aa = false) (han : r.answer = []) (hns : r.authority = [])
    (hrc : r.rcode ≠ Rcode.noError) (hop : q.header.opcode.val = 0)
    (hzone : q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
      (∀ o, q.opt? = some o → o.version.val = 0) → ¬ TransferRefusal q r → ¬ ServerFailure r →
      ∀ z ∈ Satisfiable.responder.zones, ServedZoneRules Satisfiable.responder.zones q r z) :
    ResponderFullOk Satisfiable.responder q r := by
  refine ⟨hcd, ⟨false, hra, fun _ _ h => by simp [Satisfiable.responder] at h⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, hzone,
    cnameLoopSignalled_of_no_cname fun x hx => by rw [han] at hx; cases hx⟩
  · intro h; rw [haa] at h; cases h
  · refine ⟨(fun a ha => by rw [han] at ha; cases ha), (fun _ _ _ a ha => by rw [han] at ha; cases ha)⟩
  · exact fun _ => Or.inl hrc
  · intro x hx; rw [han, hns] at hx; cases hx
  · intro h; exfalso; simp [Satisfiable.responder, hop, Opcode.query] at h

/-! ## DS on the parent side of a delegation -/

/-- A DS RR (TYPE 43; key tag 12345, algorithm 8, digest type 2) owned by `n`. -/
@[simp] def dsAt (n : Name) : RR := ⟨n, 43, 1, 3600, .fields [0x30, 0x39, 8, 2] [] []⟩

/-- RFC 4034 5: the zone `ex.` with the delegation `sub.ex.` holds the DS RR
for it at the cut, and meets `ZoneStructure`. -/
theorem ds_at_cut : ZoneStructure zoneP 1 (configuredP ++ [dsAt subExN]) := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    ?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro c hc
    simp at hc
    subst hc
    exact ⟨by decide, by decide, by decide, nsSubRR, by simp, by decide, rfl, rfl⟩
  · intro r hr _ ht hb hne
    simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.ns] at ht
    · exact absurd (by decide) hne
    · exact ⟨subExN, by simp, by decide⟩
  · intro a ha ht
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact ⟨subExN, by simp, by decide⟩

/-! ## A DS query at a served cut (RFC 4035 3.1.4.1)

The server holds the parent `ex.` (with the cut `sub.ex.`) and the child
`sub.ex.`, or the child alone. -/

/-- The child zone `sub.ex.`: its SOA, its apex NS (the delegation's NS RRSet
of the parent, RFC 2181 6.1) and the address of its name server. -/
@[simp] def soaC : RR := ⟨subExN, 6, 1, 3600, .soa nsSubN hostmasterN 1 3600 600 86400 300⟩
@[simp] def soaCSent : RR := { soaC with ttlRaw := 300 }
@[simp] def zoneC : Zone := ⟨subExN, []⟩
@[simp] def configuredC : List RR := [soaC, nsSubRR, glueA]

/-- The parent's data with the DS RR of the delegation at the cut. -/
@[simp] def configuredPDs : List RR := configuredP ++ [dsAt subExN]

/-- A server for the parent (data `parent`) and the child. -/
def respTwo (parent : List RR) : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneP, 1, parent), (zoneC, 1, configuredC)]
    held := parent ++ configuredC
    recursionAvailable := false }

/-- A server for the child only. -/
def respChild : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneC, 1, configuredC)]
    held := configuredC
    recursionAvailable := false }

@[simp] def dsQ : Question := ⟨subExN, 43, 1⟩
@[simp] def qDs : Message := ⟨hdr 60 false 0 false false 0, [dsQ], [], [], []⟩
/-- The DS RRset from the parent. -/
@[simp] def rDsYes : Message := ⟨hdr 60 true 0 true false 0, [dsQ], [dsAt subExN], [], []⟩
/-- NODATA with the parent's SOA. -/
@[simp] def rDsParentNo : Message := ⟨hdr 60 true 0 true false 0, [dsQ], [], [soaSent], []⟩
/-- NODATA with the child's SOA. -/
@[simp] def rDsChildNo : Message := ⟨hdr 60 true 0 true false 0, [dsQ], [], [soaCSent], []⟩

@[simp] def soaCQ : Question := ⟨subExN, 6, 1⟩
@[simp] def qSoaC : Message := ⟨hdr 61 false 0 false false 0, [soaCQ], [], [], []⟩
/-- The child's SOA, authoritative. -/
@[simp] def rSoaC : Message := ⟨hdr 61 true 0 true false 0, [soaCQ], [soaC], [], []⟩
/-- The parent's referral to the child. -/
@[simp] def rSoaCReferral : Message := ⟨hdr 61 true 0 false false 0, [soaCQ], [], [nsSubRR], [.rr glueA]⟩

theorem below_of_eqv' {a b : Name} (h : Name.Equiv a b) : Name.AtOrBelow a b := by
  unfold Name.Equiv at h; unfold Name.AtOrBelow; rw [h]; exact List.suffix_refl _

theorem below_trans' {a b c : Name} (h1 : Name.AtOrBelow a b) (h2 : Name.AtOrBelow b c) :
    Name.AtOrBelow a c := by
  unfold Name.AtOrBelow at *; exact List.IsSuffix.trans h2 h1

theorem contains_congr {z : Zone} {m n : Name} (h : Name.Equiv m n) : z.Contains m ↔ z.Contains n := by
  unfold Zone.Contains Name.AtOrBelow
  rw [show Name.canon m = Name.canon n from h]

/-- The three answer rules of a zone that holds no name the answer reaches. -/
theorem triple_unreached {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf)
    (hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → ¬ z.Contains n) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P := by
  refine ⟨⟨hzs, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨qn, hqn, hc, _⟩; exact absurd hc (hreach qn hqn cls _ (.question _ rfl))
  · intro qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro _ qn hqn _ _ _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro _ qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro _ qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · intro qn hqn _ n han hc; exact absurd hc.1 (hreach qn hqn _ n han)
  · rintro source - - - - ⟨qn, hqn, -, n, han, hc, -⟩; exact absurd hc.1 (hreach qn hqn _ n han)

/-- The three answer rules of a zone whose origin is every name the answer
reaches, when the rules skip the origin (`parentDs`), for an authoritative
reply. -/
theorem triple_at_apex {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf) (hP : P) (haa : r.header.aa = true)
    (hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → Name.Equiv n z.origin) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P := by
  refine ⟨⟨hzs, fun _ _ => haa, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro _ qn hqn _ _ _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro _ qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro _ qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · intro qn hqn _ n han hs; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2
  · rintro source - - - - ⟨qn, hqn, -, n, han, hs, -⟩; exact absurd ⟨hP, hreach qn hqn _ n han⟩ hs.2

/-- The three answer rules of a zone holding the one question's name, for an
authoritative NOERROR answer without CNAME RRs from a zone without CNAMEs:
every selected RR at the name is in the answer, every answer RR at the name is
the zone's, and the negative SOA rule. -/
theorem triple_inside {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {qn : Question}
    (hzs : ZoneStructure z cls conf) (hq : q.question = [qn])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname) (hnc : ∀ c ∈ conf, c.type.val ≠ RRType.cname)
    (hex : z.NameExists cls conf qn.qname) (haa : r.header.aa = true) (hrc : r.rcode = Rcode.noError)
    (hsel : ∀ a ∈ conf, a.rclass = cls → Name.Equiv a.name qn.qname →
      QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ r.answer, SameRR x a)
    (hfrom : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = cls → ∃ a ∈ conf, SameRR a x)
    (hneg : NegativeSoaTtl z conf q r) :
    ZoneAnswerComplete z cls conf q r ∧ ZoneWildcardRules z cls conf q r ∧ NegativeSoaTtl z conf q r := by
  refine ⟨⟨hzs, fun _ _ => haa, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ x hx _ _ => hno x hx⟩, ?_, hneg⟩
  · intro _ _ _ _ _ _ _ _; rw [hrc]; decide
  · intro _ _ _ _ _ _ _ _ _ c hc _ _ hct; exact absurd hct (hnc c hc)
  · intro _ qn' hqn' _ n han _ _ a ha hac hanm hs
    rw [hq, List.mem_singleton] at hqn'
    subst hqn'
    exact hsel a ha hac (hanm.trans (answerName_no_cname hno han)) hs
  · intro qn' hqn' _ n han _
    rw [hq, List.mem_singleton] at hqn'
    subst hqn'
    have heq := answerName_no_cname hno han
    have hexn : z.NameExists cls conf n := (nameExists_congr heq).mpr hex
    exact ⟨fun hne => absurd hexn hne, fun hne _ => absurd hexn hne,
      fun _ => ⟨fun _ => by rw [hrc]; decide, fun x hx hxn hxc => Or.inl (hfrom x hx (hxn.trans heq) hxc)⟩⟩

/-- `ResponderFullOk` of a reply with no recursion offered, QUERY implemented,
from its parts. -/
theorem full_of (p : Responder) {q full : Message} (hra : p.recursionAvailable = false)
    (hsup : p.supportedOpcode = fun op => op.val == Opcode.query) (hop : q.header.opcode.val = 0)
    (hcd : CdCopied q full) (hrr : RecursionResponseRules false false q full)
    (haa : AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full)
    (hcomp : AnswerRRSetsComplete p.held q full) (haxfr : AxfrAnswerOk q full)
    (hadd : AdditionalAddresses p.held full) (hz : ∀ z ∈ p.zones, ServedZoneRules p.zones q full z)
    (hloop : CnameLoopSignalledRecommended q full) :
    ResponderFullOk p q full :=
  ⟨hcd, ⟨false, by rw [hra]; exact hrr⟩, haa, ⟨hcomp, haxfr⟩, hadd,
    fun h => by rw [hsup] at h; simp [hop, Opcode.query] at h, fun _ _ _ _ _ => hz, hloop⟩

theorem aa_of {served : List (Zone × Fin (2 ^ 16))} {r : Message}
    (hq : ∀ q ∈ r.question, ∃ z ∈ served,
      (z.1.Contains q.qname ∨ ∃ c ∈ z.1.cuts, Name.Equiv q.qname c ∧ (q.qtype.val = 43 ∨ q.qtype.val = 47)) ∧
      q.qclass = z.2)
    (ha : ∀ a ∈ r.answer, ∃ z ∈ served, z.1.Contains a.name ∧ a.rclass = z.2) :
    AaOnlyForServedZones served r :=
  fun _ => ⟨hq, fun a h _ => by obtain ⟨z, hz, hc, hcl⟩ := ha a h; exact ⟨z, hz, Or.inl hc, hcl⟩⟩

theorem addrs_of {held : List RR} {r : Message} (h : ∀ x ∈ r.answer ++ r.authority, additionalTarget x = none) :
    AdditionalAddresses held r := by
  intro x hx n six ht
  rw [h x hx] at ht
  cases ht

theorem zoneStructureC : ZoneStructure zoneC 1 configuredC := by
  refine ⟨by decide, ⟨nsSubRR, by simp, rfl, rfl, rfl⟩, ⟨soaC, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configuredC] at hr
    rcases hr with rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro r hr _ ht hb hne
    simp [configuredC] at hr
    rcases hr with rfl | rfl | rfl <;> simp [RRType.ns] at ht
    exact absurd (by decide) hne
  · intro a ha ht
    simp [configuredC] at ha
    rcases ha with rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configuredC] at ha
    rcases ha with rfl | rfl | rfl <;> simp at ht

theorem configuredC_no_cname : ∀ c ∈ configuredC, c.type.val ≠ RRType.cname := by decide

/-- With a DS question, the child `sub.ex.` is a zone whose origin the
parent `ex.` (in the same responder) delegates. -/
theorem parentDs_two (parent child : List RR) {q : Message}
    (hq : ∃ qn ∈ q.question, qn.qtype.val = 43 ∧ qn.qclass = 1) :
    ParentDsAt [(zoneP, 1, parent), (zoneC, 1, child)] q (zoneC, 1, child) :=
  ⟨hq, (zoneP, 1, parent), by simp, rfl, subExN, by simp, rfl⟩

/-- The parent's rules hold for any answer whose reached names are at or
below the cut `sub.ex.`. -/
theorem parent_unreached {parent : List RR} {q r : Message} {P : Prop} (hzs : ZoneStructure zoneP 1 parent)
    (hreach : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → Name.AtOrBelow n subExN) :
    ZoneAnswerComplete zoneP 1 parent q r P ∧ ZoneWildcardRules zoneP 1 parent q r P ∧
      NegativeSoaTtl zoneP parent q r P :=
  triple_unreached hzs fun qn hqn c n han hc => hc.2 subExN (by simp) (hreach qn hqn c n han)

/-- With no CNAME in the answer, the one name reached from a question for
`sub.ex.` is `sub.ex.`. -/
theorem reach_sub {q r : Message} (hq : q.question.map (·.qname) = [subExN])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname) :
    ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → Name.Equiv n subExN := by
  intro qn hqn c n han
  have : qn.qname ∈ q.question.map (·.qname) := List.mem_map_of_mem hqn
  rw [hq, List.mem_singleton] at this
  rw [← this]
  exact answerName_no_cname hno han

/-! ### A DS query reaching the cut along a CNAME of the child

The child `sub.ex.` also holds `x.sub.ex. CNAME sub.ex.`; the query is
`x.sub.ex. DS`. The child's rules keep `x.sub.ex.` (its CNAME is copied) and
skip only its origin, where the parent answers. -/

@[simp] def xSubN : Name := nm ["x", "sub", "ex"]
@[simp] def cnX : RR := ⟨xSubN, 5, 1, 3600, .cname subExN⟩
@[simp] def configuredCX : List RR := configuredC ++ [cnX]

/-- A server for the parent (data `parent`) and the child with the CNAME. -/
def respTwoX (parent : List RR) : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zoneP, 1, parent), (zoneC, 1, configuredCX)]
    held := parent ++ configuredCX
    recursionAvailable := false }

@[simp] def xQ : Question := ⟨xSubN, 43, 1⟩
@[simp] def qX : Message := ⟨hdr 62 false 0 false false 0, [xQ], [], [], []⟩
/-- The CNAME, then the parent's DS RRset. -/
@[simp] def rXDs : Message := ⟨hdr 62 true 0 true false 0, [xQ], [cnX, dsAt subExN], [], []⟩
/-- The CNAME, then NODATA with the parent's SOA. -/
@[simp] def rXNo : Message := ⟨hdr 62 true 0 true false 0, [xQ], [cnX], [soaSent], []⟩
/-- The parent's DS RRset without the child's CNAME. -/
@[simp] def rXNoCname : Message := ⟨hdr 62 true 0 true false 0, [xQ], [dsAt subExN], [], []⟩

theorem zoneStructureCX : ZoneStructure zoneC 1 configuredCX := by
  refine ⟨by decide, ⟨nsSubRR, by simp, rfl, rfl, rfl⟩, ⟨soaC, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configuredCX] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro r hr _ ht hb hne
    simp [configuredCX] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [RRType.ns] at ht
    exact absurd (by decide) hne
  · intro a ha ht
    simp [configuredCX] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configuredCX] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp at ht

/-- The names reached from `x.sub.ex.` along an answer whose only CNAME is
`cnX`: `x.sub.ex.` and `sub.ex.`. -/
theorem reach_x {ans : List RR} (hans : ∀ r ∈ ans, r.type.val = RRType.cname → r = cnX) {c : Fin (2 ^ 16)}
    {n : Name} (h : AnswerName xQ ans c n) : Name.Equiv n xSubN ∨ Name.Equiv n subExN := by
  induction h with
  | question _ he => exact Or.inl he
  | cname r m hr =>
    obtain rfl := hans r hr ‹r.type.val = RRType.cname›
    have hd : RData.cname subExN = RData.cname m := ‹cnX.rdata = RData.cname m›
    injection hd with hm
    subst hm
    exact Or.inr rfl
  | equiv m n _ he ih =>
    rcases ih with h | h
    · exact Or.inl (Eq.trans (Eq.symm he) h)
    · exact Or.inr (Eq.trans (Eq.symm he) h)

theorem parentDs_twoX (parent : List RR) {q : Message}
    (hq : ∃ qn ∈ q.question, qn.qtype.val = 43 ∧ qn.qclass = 1) :
    ParentDsAt (respTwoX parent).zones q (zoneC, 1, configuredCX) :=
  ⟨hq, (zoneP, 1, parent), by simp [respTwoX], rfl, subExN, by simp, rfl⟩

/-- The child's rules for a reply to `x.sub.ex. DS` that copies `cnX`, holds no
other CNAME and no other RR owned by `x.sub.ex.`, NOERROR and AA set, when the
rules skip the child's origin. -/
theorem child_alias {q r : Message} {P : Prop} (hq : q.question = [xQ]) (hP : P) (hcn : cnX ∈ r.answer)
    (hans : ∀ x ∈ r.answer, x.type.val = RRType.cname → x = cnX)
    (hfrom : ∀ x ∈ r.answer, Name.Equiv x.name xSubN → x = cnX)
    (haa : r.header.aa = true) (hrc : r.rcode = Rcode.noError) :
    ZoneAnswerComplete zoneC 1 configuredCX q r P ∧ ZoneWildcardRules zoneC 1 configuredCX q r P ∧
      NegativeSoaTtl zoneC configuredCX q r P := by
  have hmem : ∀ qn ∈ q.question, qn = xQ := fun qn h => by rw [hq, List.mem_singleton] at h; exact h
  -- a reached name kept by the rules is `x.sub.ex.`
  have hx : ∀ qn ∈ q.question, ∀ c n, AnswerName qn r.answer c n → ¬ (P ∧ Name.Equiv n zoneC.origin) →
      Name.Equiv n xSubN := by
    intro qn hqn c n han hs
    rw [hmem qn hqn] at han
    rcases reach_x hans han with h | h
    · exact h
    · exact absurd ⟨hP, h⟩ hs
  have hcnc : ∀ c ∈ configuredCX, c.type.val = RRType.cname → c = cnX := by decide
  refine ⟨⟨zoneStructureCX, fun _ _ => haa, ?_, ?_, ?_, fun _ qn hqn _ _ _ _ hb => by
      rw [hmem qn hqn] at hb; exact absurd hb.1 (by decide)⟩, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _; rw [hrc]; decide
  · intro _ qn hqn _ _ _ n han _ c hc _ he hct _
    obtain rfl := hcnc c hc hct
    exact ⟨cnX, hcn, sameRR_refl _⟩
  · intro _ qn hqn _ n han hs hcond
    have heq := hx qn hqn _ n han hs.2
    rw [hmem qn hqn] at hcond
    rcases hcond with h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd ⟨cnX, by simp, rfl, Eq.symm heq, rfl⟩ h
    · exact absurd h.1 (by decide)
  · intro qn hqn _ n han hs
    have heq := hx qn hqn _ n han hs.2
    have hexn : zoneC.NameExists 1 configuredCX n := (nameExists_congr heq).mpr (by decide)
    exact ⟨fun hne => absurd hexn hne, fun hne _ => absurd hexn hne,
      fun _ => ⟨fun _ => by rw [hrc]; decide, fun y hy hyn _ => by
        rw [hfrom y hy (Eq.trans hyn heq)]
        exact Or.inl ⟨cnX, by simp, sameRR_refl _⟩⟩⟩
  · rintro source hsrc - - - ⟨qn, hqn, -, n, han, hs, hnc⟩
    have heq := hx qn hqn _ n han hs.2
    have hsc : source.rclass = 1 := by
      simp [configuredCX] at hsrc
      rcases hsrc with rfl | rfl | rfl | rfl <;> rfl
    exact absurd ⟨cnX, hcn, rfl, by rw [hsc]; rfl, Eq.symm heq⟩ hnc

section BesideCname
open Dns.AuditWitnesses

@[simp] def anSig : RR := ⟨anN, 46, 1, 300, .unknown [0, 5, 8, 2]⟩
@[simp] def zdataSig : List RR := [soaRR, ns1RR, nsA, wwwA, anCnameWww, anSig]
@[simp] def sigAnQ : Question := ⟨anN, 46, 1⟩
@[simp] def qSigAn : Message := ⟨hdr 230 false 0 false false 0, [sigAnQ], [], [], []⟩
@[simp] def rSigAn : Message := ⟨hdr 230 true 0 true false 0, [sigAnQ], [anSig], [], []⟩
@[simp] def rSigAnCname : Message :=
  ⟨hdr 230 true 0 true false 0, [sigAnQ], [anCnameWww, anSig], [soaSent], []⟩
@[simp] def rSigAnFollowed : Message :=
  ⟨hdr 230 true 0 true false 0, [sigAnQ], [anCnameWww], [soaSent], []⟩

theorem zsSig : ZoneStructure zone 1 zdataSig := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [zdataSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
    exact sameRR_refl _
  · intro r hr _ ht _ hne
    simp [zdataSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RRType.ns] at ht
    exact absurd rfl hne
  · intro a ha ht
    simp [zdataSig] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [zdataSig] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

@[simp] def wcSig : RR := ⟨wcCnameOwnerN, 46, 1, 300, .unknown [0, 5, 8, 3]⟩
@[simp] def wcSigData : List RR := [soaRR, ns1RR, nsA, wcCnameRR, targetA, wcSig]
@[simp] def sigWcQ : Question := ⟨wcQueryN, 46, 1⟩
@[simp] def qSigWc : Message := ⟨hdr 231 false 0 false false 0, [sigWcQ], [], [], []⟩
@[simp] def rSigWc : Message :=
  ⟨hdr 231 true 0 true false 0, [sigWcQ], [{ wcSig with name := wcQueryN }], [], []⟩
@[simp] def rSigWcCname : Message :=
  ⟨hdr 231 true 0 true false 0, [sigWcQ], [wcSynthCname, { wcSig with name := wcQueryN }], [], []⟩

theorem wcSig_star : ∀ w ∈ wcSigData,
    Label.canon wildcardLabel ∈ Name.canon w.name → w.name = wcCnameOwnerN := by
  intro w hw hmem
  simp [wcSigData] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (revert hmem; decide)

end BesideCname
end Dns.ResponderWitnesses

end

section

/-!
# Witnesses for the soft-error clause of `LookupOk`

A lookup that sent a query and used no reply ends with a temporary failure,
and only for a reason `Lookup.SoftErrorAllowed` gives (RFC 1035 7.1, RFC 1123
6.1.3.3 (2), RFC 6891 6.2.2, RFC 2181 9). One lookup per reason meets the
clause:

* `workUsed`: one transmission and 127 units of other work, of 128;
* `l5`: four transmissions of one query to one server, the most allowed;
* `pastDeadline`: one transmission, then the client's deadline passed;
* `allFailed`: the one server the client gave answered SERVFAIL;
* `ednsRefused`: EDNS required, and the server answered the OPT query with
  FORMERR without OPT;
* `tcOverTcp`: a reply with TC set came over TCP;
* `unreachable` on `requestor4`: server A answered SERVFAIL and server B is
  IPv6 on a host with only an IPv4 source (`unreachable_rejected`: on a host
  with an IPv6 source too, no reason holds).

`oneShot`, which sent one query and gave up with none of these, breaks the
clause (and `AuditClaudeWitnesses.one_shot_lookup_ok`: it is not `LookupOk`).
-/

namespace Dns.SoftErrorWitnesses

open Dns.Run Dns.Resolver Dns.Satisfiable

set_option maxRecDepth 100000

/-- The soft-error clause of `LookupOk`. -/
def SoftErrorClause (p : Requestor) (l : Lookup) : Prop :=
  0 < l.transmissions → l.used = none →
    l.result = some .temporaryFailure ∧ l.SoftErrorAllowed p

/-- `SoftErrorClause` is the clause `LookupOk` states. -/
theorem lookupOk_softError {p : Requestor} {l : Lookup} (h : LookupOk p l) :
    SoftErrorClause p l :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- One query to the second server and a soft error, with no reason given. -/
def oneShot : Lookup := Liveness.finish Liveness.deadPrefix

/-- Work: one transmission and 127 other units use up all 128. -/
def workUsed : Lookup := { oneShot with otherWork := 127 }

theorem workUsed_ok : SoftErrorClause requestor workUsed :=
  fun _ _ => ⟨rfl, Or.inl (by decide)⟩

/-- Retry limit: `l5` sent its query to the second server `1 + 3` times. -/
theorem l5_ok : SoftErrorClause requestor l5 :=
  lookupOk_softError lookup_l5

/-- Deadline: the client's deadline of 1020 passed; the lookup ended at 1030. -/
def pastDeadline : Lookup := { oneShot with deadline := some 1020, ended := 1030 }

theorem pastDeadline_ok : SoftErrorClause requestor pastDeadline := by
  refine fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨1020, rfl, by decide, fun e he => ?_⟩))⟩
  simp [pastDeadline, oneShot, Liveness.finish, Liveness.deadPrefix] at he
  subst he
  decide

/-- SERVFAIL from the second server to the query `q9`. -/
@[simp] def rS : Message := ⟨hdr 9 true 0 false false 2, [wwwQ], [], [], []⟩

/-- Every server failed: the one server the client gave answered SERVFAIL. -/
def allFailed : Lookup :=
  { oneShot with
    log := [.sent 1000 .udp (client 40003) server2 (b q9),
      .received 1010 .udp server2 (client 40003) (b rS)],
    servers := [server2] }

theorem allFailed_ok : SoftErrorClause requestor allFailed := by
  refine fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [allFailed], ?_⟩)))⟩
  intro dst hd
  simp only [allFailed, List.mem_singleton] at hd
  subst hd
  exact ⟨1, 0, q9, rS, .udp, client 40003, answers_of (by decide +kernel), by decide +kernel,
    by decide, by decide⟩

/-- EDNS required and refused: the server answered the OPT query `qE` with
FORMERR without OPT. -/
def ednsRefused : Lookup :=
  { oneShot with
    log := [.sent 1000 .udp (client 40004) server (b BackoffWitnesses.qE),
      .received 1040 .udp server (client 40004) (b BackoffWitnesses.rF)],
    ednsRequired := true }

theorem ednsRefused_ok : SoftErrorClause requestor ednsRefused :=
  fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, 0, BackoffWitnesses.qE,
    BackoffWitnesses.rF, answers_of (by decide +kernel), by decide, Or.inr rfl⟩))))⟩

/-- A truncated reply to the query `q9` over the TCP connection. -/
@[simp] def rT : Message := ⟨hdr 9 true 0 false true 0, [wwwQ], [], [], []⟩

/-- A truncated reply over TCP: no larger channel is left. -/
def tcOverTcp : Lookup :=
  { oneShot with
    log := [.sent 1000 (.tcp 1) (client 40100) server (b q9),
      .received 1010 (.tcp 1) server (client 40100) (b rT)] }

theorem tcOverTcp_ok : SoftErrorClause requestor tcOverTcp :=
  fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, q9, rT, 1,
    client 40100, server, answers_of (by decide +kernel), rfl, by decide +kernel⟩)))))⟩

/-- None of the reasons: one query, then a soft error, breaks the clause. -/
theorem oneShot_rejected : ¬ SoftErrorClause requestor oneShot := by
  intro h
  exact softError_none (by decide) (by decide) rfl
    (Or.inr ⟨server, by simp [oneShot, Liveness.finish, Liveness.deadPrefix],
      replyAt_none_of (by simp [oneShot, Liveness.finish, Liveness.deadPrefix])⟩) rfl rfl
    (fun t c src dst b hm => by simp [oneShot, Liveness.finish, Liveness.deadPrefix] at hm)
    (h (by decide) rfl).2

/-- An IPv6 server, and an IPv6 source of the host. -/
@[simp] def server6 : Endpoint := ⟨[0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x35], 53⟩
@[simp] def client6 : Endpoint := ⟨[0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9], 40003⟩

/-- A host with only an IPv4 source. -/
def requestor4 : Requestor := { requestor with sources := some [client 40003] }

/-- A host with an IPv4 and an IPv6 source. -/
def requestor46 : Requestor := { requestor with sources := some [client 40003, client6] }

/-- Servers A (IPv4), which answered SERVFAIL, and B (IPv6). -/
def unreachable : Lookup := { allFailed with servers := [server2, server6] }

theorem unreachable_no_reply (opq : Bool) (i : Nat) (on : Transport) (rd : Endpoint) (r : Message) :
    unreachable.replyAt opq i ≠ some (on, server6, rd, r) := by
  unfold Lookup.replyAt
  match i with
  | 0 => simp [unreachable, allFailed]
  | 1 =>
    simp only [unreachable, allFailed, oneShot, Liveness.finish, Liveness.deadPrefix,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    split <;> simp
  | i + 2 => simp [unreachable, allFailed]

/-- On the IPv4-only host the IPv6 server cannot be reached: the new reason
(every server removed, at its limit or unreachable) allows the soft error. -/
theorem unreachable_ok : SoftErrorClause requestor4 unreachable := by
  refine fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨by simp [unreachable], ?_⟩)))))⟩
  intro dst hd
  simp only [unreachable, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact Or.inl ⟨1, 0, q9, rS, .udp, client 40003, answers_of (by decide +kernel),
      by decide +kernel, by decide, by decide⟩
  · refine Or.inr (Or.inr (Or.inr ⟨[client 40003], rfl, ?_⟩))
    intro src hs
    simp only [List.mem_singleton] at hs
    subst hs
    simp [Endpoint.SameFamily]

/-- The same lookup on a host with an IPv6 source too breaks the clause: none
of the reasons holds. The first six do not read the host's sources, so they
fail on `requestor4` as well, and `unreachable_ok` rests on the seventh. -/
theorem unreachable_rejected : ¬ SoftErrorClause requestor46 unreachable := by
  intro h
  have hu : unreachable.transmissions = 1 := by decide
  rcases (h (by decide) rfl).2 with h | ⟨dst, h | h⟩ | ⟨t, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ |
      ⟨i, j, q, r, c, qs, qd, -, -, h⟩ | ⟨-, h⟩
  · revert h; decide
  · have := sendsTo_le unreachable .udp dst unreachable.question
    simp only [requestor46, requestor, limits] at h; omega
  · have := sendsTcp_le unreachable dst unreachable.question
    simp only [requestor46, requestor, limits] at h; omega
  · cases h
  · obtain ⟨i, j, q, r, on, rd, -, hr, -⟩ := h server6 (by simp [unreachable])
    exact unreachable_no_reply _ _ _ _ _ hr
  · cases h
  · obtain ⟨t, b, hm⟩ := queryAt_mem h
    simp [unreachable, allFailed] at hm
  · rcases h server6 (by simp [unreachable]) with ⟨i, j, q, r, on, rd, -, hr, -⟩ | h | h |
        ⟨srcs, hs, hno⟩
    · exact unreachable_no_reply _ _ _ _ _ hr
    · revert h; decide
    · revert h; decide
    · simp only [requestor46, Option.some.injEq] at hs
      subst hs
      exact hno client6 (by simp) (by simp [Endpoint.SameFamily])

end Dns.SoftErrorWitnesses

end
