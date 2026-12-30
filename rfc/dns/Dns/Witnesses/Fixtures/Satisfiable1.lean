import Dns.Facts.Run
import Dns.Facts.DoNothing
import Dns.Facts.Liveness
import Dns.Facts.Roles

-- The big TXT record keeps its two character-strings as `List.replicate`:
-- simp does not write out their 510 octets.
attribute [-simp] List.reduceReplicate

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

/-- An answer without a CNAME holds no CNAME loop. -/
theorem no_loop_of_no_cname {qn : Question} {ans : List RR}
    (h : ∀ a ∈ ans, a.type.val ≠ RRType.cname) : ¬ FollowedCnameLoop qn ans := by
  rintro ⟨-, -, chain, last, _, mem, links, -⟩
  cases chain with
  | nil => exact h last (mem last (by simp)) links.1
  | cons first rest => exact h first (mem first (by simp)) links.1

theorem generalLookup_single {qn : Question} {r : Message} {a : RR}
    (hrc : r.rcode = Rcode.noError) (hans : r.answer = [a])
    (hn : Name.Equiv a.name qn.qname) (hc : a.rclass = qn.qclass) (ht : qn.qtype.val = a.type.val)
    (hty : a.type.val ≠ RRType.cname) :
    GeneralLookupResultRecommended qn r (.data [a]) := by
  have hm : QuestionMatchesRR qn r.answer a := ⟨.question _ hn, Or.inr hc, Or.inl ht⟩
  refine ⟨fun h => absurd (hrc.symm.trans h) (by decide), fun h => absurd hrc h, fun _ => ?_⟩
  have calm : ¬ FollowedCnameLoop qn r.answer := no_loop_of_no_cname (by simpa [hans] using hty)
  refine ⟨fun _ => ⟨fun loop => absurd loop calm, fun _ => ⟨[a], rfl, fun x => ?_⟩⟩, fun hno => absurd ⟨a, by simp [hans], hm⟩ hno⟩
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
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl (by decide)⟩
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
    exact ⟨.data [bigTxt], rfl, generalLookup_single rfl rfl rfl rfl rfl (by decide)⟩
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
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl (by decide)⟩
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


end Dns.Satisfiable

end
