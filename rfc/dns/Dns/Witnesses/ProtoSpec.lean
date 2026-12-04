import Dns.Witnesses.Fixtures
import TcpProtoSpec
import TimersSpec.TickRate

-- The big TXT record keeps its two character-strings as `List.replicate`:
-- simp does not write out their 510 octets.
attribute [-simp] List.reduceReplicate

set_option linter.unusedSimpArgs false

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
/-- Octet 3 of the header is RA, Z, AD, CD and RCODE from the most
significant bit (RFC 2535 6.1): 0x20 is AD, 0x10 is CD, 0x40 is Z. -/
example : (decodeHeader [0, 0, 1, 0x20]).ad = true ∧ (decodeHeader [0, 0, 1, 0x20]).zBit = false ∧
    (decodeHeader [0, 0, 1, 0x10]).cd = true ∧ (decodeHeader [0, 0, 1, 0x10]).zBit = false ∧
    (decodeHeader [0, 0, 1, 0x40]).zBit = true ∧ (decodeHeader [0, 0, 1, 0x40]).ad = false ∧
    (decodeHeader [0, 0, 1, 0x40]).cd = false := by
  decide

/-- RFC 6840 5.7, RFC 4035 4.6: a query with AD set, and one with AD and CD
set, meet the sender rules for queries. -/
example : QuerySenderRules { sampleQuery with header := { sampleHeader with z := 2 } } ∧
    QuerySenderRules { sampleQuery with header := { sampleHeader with z := 3 } } := by
  simp +decide [QuerySenderRules, SenderRules, sampleQuery, sampleHeader, Message.records,
    Message.additionalRRs]

/-- A response with AD clear meets the AD rule even when nothing is
authentic; one with AD set and an answer does not. -/
example : AdResponseRule (fun _ => False) (sampleFull [sampleAlias] []) ∧
    ¬ AdResponseRule (fun _ => False)
      { sampleFull [sampleAlias] [] with header := { sampleHeader with qr := true, z := 2 } } := by
  refine ⟨adResponseRule_of_ad_false _ (by decide), ?_⟩
  intro h
  have := h rfl (by decide) sampleAlias (by simp [sampleFull])
  simp [CnameSynthesizable, sampleAlias] at this

/-- RFC 2308 section 2: both ordinary and CNAME-preceded referrals need
their NS, including the mixed authoritative-CNAME case with AA set. -/
example : AuthorityRequired sampleQuery (sampleFull [] [sampleNs]) sampleNs ∧
    AuthorityRequired sampleQuery (sampleFull [sampleAlias] [sampleNs] 0 true) sampleNs := by
  simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, sampleQuery,
    sampleFull, sampleAlias, sampleNs, RRType.any, RRType.mailb, RRType.maila,
    RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf]

/-- RFC 2308 sections 2 and 3: NXDOMAIN, NODATA and a CNAME followed by
NODATA all require SOA; accompanying NS data does not become a referral. -/
example : AuthorityRequired sampleQuery (sampleFull [] [sampleSoa] 3 true) sampleSoa ∧
    AuthorityRequired sampleQuery (sampleFull [] [sampleSoa] 0 true) sampleSoa ∧
    AuthorityRequired sampleQuery (sampleFull [sampleAlias] [sampleNs, sampleSoa] 0 true) sampleSoa ∧
    ¬ AuthorityRequired sampleQuery (sampleFull [sampleAlias] [sampleNs, sampleSoa] 0 true) sampleNs := by
  simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, sampleQuery,
    sampleFull, sampleAlias, sampleNs, sampleSoa, RRType.any, RRType.mailb,
    RRType.maila, RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf]

/-- The RRSIG beside the CNAME does not end the answer: the referral at the
CNAME's target needs its NS. -/
example : AuthorityRequired sigQuery (sigFull [sigA, sampleAlias] [sampleNs]) sampleNs := by
  refine Or.inr ⟨rfl, rfl, ?_, ?_⟩
  · intro ht
    obtain ⟨r, hr, -, -, hs, hx⟩ := ht ⟨[[97]], 46, 1⟩ (by simp [sigQuery]) (Or.inl rfl)
    simp only [sigFull, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases hx with hx | hx
      · exact absurd hx (by decide)
      · exact hx ⟨sampleAlias, by simp [sigFull], rfl, rfl, rfl⟩
    · exact absurd hs (by decide)
  · rintro ⟨x, hx, hxt, -⟩
    simp only [sigFull, List.mem_singleton] at hx
    subst hx
    exact absurd hxt (by decide)

/-- The same RRSIG at a name with no CNAME is the terminal answer: NS data
beside it is optional. -/
example : ¬ AuthorityRequired sigQuery (sigFull [sigA] [sampleNs]) sampleNs := by
  have terminal : TerminalAnswer sigQuery (sigFull [sigA] [sampleNs]) 1 := by
    intro qn hqn _
    have eq : qn = ⟨[[97]], 46, 1⟩ := by simpa [sigQuery] using hqn
    subst qn
    refine ⟨sigA, by simp [sigFull], rfl, .question _ rfl, Or.inl rfl, Or.inr ?_⟩
    rintro ⟨c, hc, -, hct, -⟩
    simp only [sigFull, List.mem_singleton] at hc
    subst hc
    exact absurd hct (by decide)
  rintro (h | h)
  · rcases h.1 with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact h.2.2.1 terminal

/-- RFC 2181 section 9: NS authority beside a completed positive answer
is optional. Its mere presence must not force TC if it is omitted. -/
example : let a : RR := ⟨[[97]], 1, 1, 60, .a 1⟩
    ¬ AuthorityRequired sampleQuery (sampleFull [a] [sampleNs] 0 true) sampleNs := by
  dsimp
  have terminal : TerminalAnswer sampleQuery
      (sampleFull [⟨[[97]], 1, 1, 60, .a 1⟩] [sampleNs] 0 true) 1 := by
    intro qn hqn
    have eq : qn = ⟨[[97]], 1, 1⟩ := by simpa [sampleQuery] using hqn
    subst qn
    intro _
    refine ⟨⟨[[97]], 1, 1, 60, .a 1⟩, by simp [sampleFull], rfl, ?_, Or.inl rfl, ?_⟩
    · exact AnswerName.question _ (by rfl)
    · right
      rintro ⟨c, hc, -, hct, -⟩
      simp only [sampleFull, List.mem_singleton] at hc
      subst hc
      exact absurd hct (by decide)
  intro required
  rcases required with required | required
  · rcases required.1 with h | ⟨-, h⟩
    · exact (by decide : sampleNs.type.val ≠ RRType.soa) h
    · exact (by decide : isDnssecAuthorityType sampleNs.type.val ≠ true) h
  · exact required.2.2.1 terminal

/-- CLASS ANY can combine a positive answer in one class and a referral in
another. Neither that answer nor an SOA in another class makes the NS
optional (RFC 1035 section 4.1.2; RFC 2181 sections 5.1 and 6). -/
example : let q := { sampleQuery with question := [⟨[[97]], 1, 255⟩] }
    let ns := { sampleNs with rclass := 3 }
    let a : RR := ⟨[[97]], 1, 1, 60, .a 1⟩
    let full := { sampleFull [a] [ns, sampleSoa] with question := q.question }
    AuthorityRequired q full ns := by
  simp +decide [AuthorityRequired, TerminalAnswer, sampleQuery, sampleFull, sampleNs, sampleSoa]

/-- RFC 2308 sections 3 and 4: the ordinary TTL is not raised to MINIMUM;
the negative SOA instead uses min(3600, 90). -/
example : ZoneResponseTtl ⟨[], []⟩ [sampleNs]
      sampleNs sampleNs ∧
    NegativeSoaTtl ⟨[], []⟩ [sampleSoa] sampleQuery
      (sampleFull [] [{ sampleSoa with ttlRaw := 90 }] 3 true) := by
  constructor
  · simp +decide [ZoneResponseTtl, SameRR, SameRRSet, Name.AtOrBelow, Name.Equiv]
  · intro source member _ _ _ _
    have eq : source = sampleSoa := by simpa using member
    subst source
    refine ⟨[[110]], [[114]], 1, 60, 30, 3600, 90,
      rfl, { sampleSoa with ttlRaw := 90 }, by simp [sampleFull], ?_, rfl⟩
    simp +decide [SameRR, SameRRSet, Name.Equiv]

/-- RFC 2782 Target: root denotes unavailable service and causes no address
lookups. Other parsed SRV targets retain dual-stack additional processing. -/
example : additionalTarget ⟨[], 33, 1, 60, .fields [0, 0, 0, 0, 0, 80] [[]] []⟩ = none ∧
    additionalTarget ⟨[], 33, 1, 60, .fields [0, 0, 0, 0, 0, 80] [[[120]]] []⟩ =
      some ([[120]], true) := by decide +kernel

/-- A mixed CNAME/referral with its NS omitted and TC clear is forbidden,
for every channel limit and every pair of encoder byte strings. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) :
    ¬ Truncation limit sampleQuery (sampleFull [sampleAlias] [sampleNs] 0 true) fb
      (sampleFull [sampleAlias] [] 0 true) rb := by
  intro h
  have needed : AuthorityRequired sampleQuery
      (sampleFull [sampleAlias] [sampleNs] 0 true) sampleNs := by
    simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, sampleQuery,
      sampleFull, sampleAlias, sampleNs, RRType.any, RRType.mailb, RRType.maila,
      RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf]
  have tc := truncation_required_tc h sampleNs
    (by simp [Message.records, sampleFull])
    (Or.inr (Or.inl ⟨by simp [sampleFull], needed⟩))
    (by decide +kernel)
  cases tc

/-- The same rejection applies to a negative response that silently drops
its required SOA. An external authority predicate cannot bypass this rule. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) :
    ¬ Truncation limit sampleQuery (sampleFull [] [sampleSoa] 3 true) fb
      (sampleFull [] [] 3 true) rb := by
  intro h
  have needed : AuthorityRequired sampleQuery (sampleFull [] [sampleSoa] 3 true) sampleSoa := by
    simp +decide [AuthorityRequired, sampleFull, sampleSoa]
  have tc := truncation_required_tc h sampleSoa
    (by simp [Message.records, sampleFull])
    (Or.inr (Or.inl ⟨by simp [sampleFull], needed⟩))
    (by simp [Message.records, sampleFull, Message.additionalRRs])
  cases tc


/-- The address of `n.t` is in-domain glue; the address of `s` is not. -/
example (glue : List RR) (tc : Bool) :
    InDomainGlue glueQuery (glueReferral glue tc) inDomainGlue ∧
      ¬ InDomainGlue glueQuery (glueReferral glue tc) siblingGlue := by
  refine ⟨⟨by decide, inDomainNs, by simp [glueReferral], glue_ns_required glue tc, by decide,
    rfl, [[110], [116]], rfl, rfl, by simp +decide [Name.AtOrBelow]⟩, ?_⟩
  rintro ⟨_, ns, hns, _, _, _, t, hd, he, hb⟩
  simp only [glueReferral, List.mem_cons, List.not_mem_nil, or_false] at hns
  rcases hns with rfl | rfl
  · simp only [inDomainNs, RData.ns.injEq] at hd
    subst hd
    exact absurd he (by simp +decide [Name.Equiv])
  · simp only [siblingNs, RData.ns.injEq] at hd
    subst hd
    exact absurd hb (by simp +decide [Name.AtOrBelow])

/-- Case 2: only the in-domain glue does not fit. A referral sent without
it and with TC clear is forbidden, for every limit and encoding. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) :
    ¬ Truncation limit glueQuery (glueReferral [inDomainGlue, siblingGlue] false) fb
      (glueReferral [siblingGlue] false) rb := by
  intro h
  have tc := truncation_required_tc h inDomainGlue
    (by simp [Message.records, glueReferral, Message.additionalRRs])
    (Or.inr (Or.inr ⟨by simp [glueReferral, Message.additionalRRs],
      by decide, inDomainNs, by simp [glueReferral], glue_ns_required _ _, by decide,
      rfl, [[110], [116]], rfl, rfl, by simp +decide [Name.AtOrBelow]⟩))
    (by simp +decide)
  cases tc

/-- Case 3: only the sibling glue does not fit. Its omission alone is no
reason for TC, so a referral sent without it has TC clear. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) (tc : Bool)
    (h : Truncation limit glueQuery (glueReferral [inDomainGlue, siblingGlue] false) fb
      (glueReferral [inDomainGlue] tc) rb) : tc = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, htc, _⟩ := h
  cases tc
  · rfl
  · obtain ⟨r, hr, hneed, hmiss⟩ := htc.mp rfl
    have hr' : r = siblingGlue := by
      simp [Message.records, glueReferral, Message.additionalRRs] at hr hmiss
      rcases hr with rfl | rfl | rfl | rfl <;> simp_all
    subst hr'
    rcases hneed with ha | ⟨ha, _⟩ | ⟨_, ⟨_, ns, hns, _, _, _, t, hd, he, hb⟩⟩
    · simp [glueReferral] at ha
    · simp [glueReferral, siblingGlue, inDomainNs, siblingNs] at ha
    · simp only [glueReferral, List.mem_cons, List.not_mem_nil, or_false] at hns
      rcases hns with rfl | rfl
      · simp only [inDomainNs, RData.ns.injEq] at hd
        subst hd
        exact absurd he (by simp +decide [Name.Equiv])
      · simp only [siblingNs, RData.ns.injEq] at hd
        subst hd
        exact absurd hb (by simp +decide [Name.AtOrBelow])

/-- RFC 1034 section 4.3.2 and RFC 4343 section 3: an alias of `a` whose
target is spelled `T` reaches the A RR owned by `t`, so the response is a
positive terminal answer, not a negative one. -/
example :
    TerminalAnswer sampleQuery
      (sampleFull [⟨[[97]], 5, 1, 60, .cname [[84]]⟩, ⟨[[116]], 1, 1, 60, .a 1⟩] []) 1 := by
  intro qn hq _
  have hqn : qn = ⟨[[97]], 1, 1⟩ := by simpa [sampleQuery] using hq
  subst hqn
  refine ⟨⟨[[116]], 1, 1, 60, .a 1⟩, by simp [sampleFull], rfl, ?_, by decide, ?_⟩
  · exact .equiv [[84]] [[116]]
      (.cname ⟨[[97]], 5, 1, 60, .cname [[84]]⟩ [[84]] (by simp [sampleFull]) rfl rfl rfl
        (.question _ rfl) (by decide) (by decide))
      (by unfold Name.Equiv; decide)
  · right
    rintro ⟨c, hc, -, hct, hcn⟩
    simp only [sampleFull, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hcn (by unfold Name.Equiv; decide)
    · exact absurd hct (by decide)
/-- RFC 3597 section 3: opaque bytes, even pointer-shaped ones, are retained
exactly. Unknown RDATA never mutates the table of parsed name fields. -/
example : decodeRData [192, 12, 1, 120, 0] true [] .unknown 0 5 =
    .ok (.unknown [192, 12, 1, 120, 0], []) := by rfl

/-- RFC 2230 section 3 and RFC 2874 section 3.1: KX/A6 are IN-specific;
other classes are unknown formats. A6 reception ignores leading pad bits. -/
example : rdataFormat 36 3 = .unknown ∧ rdataFormat 38 3 = .unknown ∧
    (decodeRData [127, 255, 0] true [] .a6 0 3).isOk = true := by decide +kernel

/-- RFC 3597 section 4: every named legacy format is decompressed by the
recommended receiver, while the same bytes cannot be emitted by a sender.
The pointer refers to a completed root owner at offset 12. -/
example : (let cases : List (RDataFormat × Bytes) :=
    [(.rp, [192, 12, 192, 12]), (.afsdb, [0, 1, 192, 12]),
     (.rt, [0, 1, 192, 12]), (.sig, List.replicate 18 0 ++ [192, 12, 1]),
     (.px, [0, 1, 192, 12, 192, 12]), (.nxt, [192, 12, 0, 0, 0, 2]),
     (.naptr, [0, 1, 0, 1, 0, 0, 0, 192, 12]),
     (.srv, [0, 1, 0, 2, 0, 80, 192, 12])]
    cases.all (fun (fmt, data) =>
      let msg := List.replicate 23 0 ++ data
      (decodeRData msg true [(12, [])] fmt 23 msg.length).isOk &&
      !(decodeRData msg false [(12, [])] fmt 23 msg.length).isOk)) = true := by decide +kernel

/-- RFC 3597 sections 3 and 4: legacy SRV is expanded to a relocatable
target, preserving its fixed fields; the received pointer is not copied. -/
example : (let wire := extensionPacket 33 [0, 1, 0, 2, 0, 80, 192, 12] 29
    match decodeLenient wire with
    | .ok m => (m.answer.map RR.rdata).head? ==
        some (.fields [0, 1, 0, 2, 0, 80] [[]] [])
    | .error _ => false) = true := by decide +kernel

/-- RFC 4034 section 3.1.7 and RFC 1035 section 4.1.4: an actual RRSIG
signer name is available to a later compressed owner. -/
example : (match decode (extensionPacket 46 (List.replicate 18 0 ++ [1, 120, 0, 7]) 41) with
    | .ok m => m.answer.map RR.name == [[], [[120]]]
    | .error _ => false) = true := by decide +kernel

/-- A signature's coincidental name-shaped bytes are not a name field.
Both profiles reject the pointer, rather than scanning binary payloads. -/
example : (let wire := extensionPacket 46 (List.replicate 18 0 ++ [1, 120, 0, 1, 121, 0]) 44
    match decode wire, decodeLenient wire with
    | .error .pointerNotPrior, .error .pointerNotPrior => true
    | _, _ => false) = true := by decide +kernel

/-- RFC 1183 section 2.2: both RP names introduce exact occurrences. -/
example : (match decode (extensionPacket 17 [1, 120, 0, 1, 121, 0] 26) with
    | .ok m => m.answer.map RR.name == [[], [[121]]]
    | .error _ => false) = true := by decide +kernel

/-- RFC 3597 sections 2 and 3: unknown binary data stays exact, and its
name-shaped bytes do not introduce pointer targets in either profile. -/
example : (let wire := extensionPacket 65400 [1, 120, 0] 23
    match decode wire, decodeLenient wire with
    | .error .pointerNotPrior, .error .pointerNotPrior => true
    | _, _ => false) = true := by decide +kernel

/-- RFC 3403 section 4.1: an overrun character-string cannot swallow the
NAPTR replacement; RFC 2782 Target: the target must fill RDLENGTH. -/
example : (match decodeRData [0, 0, 0, 0, 8] true [] .naptr 0 5,
    decodeRData [0, 0, 0, 0, 0, 80, 0, 0] true [] .srv 0 8 with
    | .error .characterStringPastEnd, .error .rdataLengthMismatch => true
    | _, _ => false) = true := by decide +kernel

/-- RFC 3597 section 4: unlike legacy SIG, RRSIG compression is not
enabled by the recommended compatibility profile. -/
example : (decodeRData (List.replicate 18 0 ++ [192, 0, 1]) true [(0, [])]
    .rrsig 0 21).isOk = false := by decide +kernel

/-- RFC 9460 section 2.2: duplicate service parameter keys fail the wire
envelope grammar, while unknown parameter values are retained. -/
example : (decodeRData [0, 1, 0, 0, 9, 0, 0, 0, 9, 0, 0] false []
      .svcb 0 11).isOk = false ∧
    (decodeRData [0, 1, 0, 0, 9, 0, 1, 255] false [] .svcb 0 8).isOk = true :=
  by decide +kernel

/-- RFC 1035 4.1.1: the header is mandatory. -/
example : decode [] = .error .headerTooShort := by rfl

/-- RFC 6891 section 7: an OPT identified by TYPE still requires FORMERR
when the rest of its fixed fields is missing. -/
example : MustReplyFormErr false
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 41] := by
  unfold MustReplyFormErr
  decide +kernel

/-- RFC 6891 section 7: an OPT RDLENGTH extending beyond the datagram also
requires FORMERR, even though option parsing has not started. -/
example : MustReplyFormErr false
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
     0, 0, 41, 2, 0, 0, 0, 0, 0, 0, 1] := by
  unfold MustReplyFormErr
  decide +kernel

/-- RFC 1035 4.1.4 and RFC 2782 Target: an uncompressed SRV target is a
prior name occurrence available to a later compressed owner. -/
example : (match decode
    [0, 0, 128, 0, 0, 0, 0, 2, 0, 0, 0, 0,
     0, 0, 33, 0, 1, 0, 0, 0, 60, 0, 9, 0, 0, 0, 0, 0, 80, 1, 120, 0,
     192, 29, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4] with
    | .ok m => m.answer.map RR.name == [[], [[120]]]
    | .error _ => false) = true := by decide +kernel

/-- RFC 1035 4.1.4, RFC 3597 section 7: a lowercase second name may use a
pointer to an earlier uppercase spelling. Canonical meaning and literal
spelling must both agree, so a bare case-insensitive comparison is not used. -/
example : (let wire : Bytes :=
    [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
     1, 65, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1]
    match decode wire with
    | .ok actual =>
      let source := { actual with question :=
        [{ qname := [[65]], qtype := 1, qclass := 1 },
         { qname := [[97]], qtype := 1, qclass := 1 }] }
      actual.canon == source.canon && source.literalSpelling wire
    | .error _ => false) = true := by decide +kernel

/-- RFC 3597 section 3: without a pointer, changing literal case is not
justified by compression. -/
example : Name.literalSpelling [1, 65, 0] 0 [[97]] = false := by decide +kernel

end
section RfcExamples
/-- RFC 1035 section 4.1.4: F.ISI.ARPA, FOO.F.ISI.ARPA, ARPA and root. -/
example : (match (do
    let (a, ae, ta) ← decodeName compressionDiagram [] 93 20
    let (b, be, tb) ← decodeName compressionDiagram ta 93 40
    let (c, ce, tc) ← decodeName compressionDiagram tb 93 64
    let (d, de, _) ← decodeName compressionDiagram tc 93 92
    pure (a, ae, b, be, c, ce, d, de) : Except DecodeError _) with
    | .ok result => result ==
      ([asciiLabel "F", asciiLabel "ISI", asciiLabel "ARPA"], 32,
       [asciiLabel "FOO", asciiLabel "F", asciiLabel "ISI", asciiLabel "ARPA"], 46,
       [asciiLabel "ARPA"], 66, [], 93)
    | .error _ => false) = true := by decide +kernel

/-- RFC 1035 section 3.5: the four gateway interfaces in its example. -/
example : ([0x0a020016, 0x1a000067, 0x0a00004d, 0x120a0004] : List (Fin (2^32))).map
    inAddrArpaName =
    ([ ["22", "0", "2", "10"], ["103", "0", "0", "26"],
       ["77", "0", "0", "10"], ["4", "0", "10", "18"] ].map
      fun labels => (labels ++ ["in-addr", "arpa"]).map asciiLabel) := by decide

/-- RFC 1035 section 3.5 explicitly locates address 10.2.0.52 here. -/
example : inAddrArpaName 0x0a020034 =
    (["52", "0", "2", "10", "in-addr", "arpa"].map asciiLabel) := by decide

/-- RFC 3596 section 2.5: 4321:0:1:2:3:4:567:89ab. -/
example : ip6ArpaName 0x432100000001000200030004056789ab =
    (["b", "a", "9", "8", "7", "6", "5", "0", "4", "0", "0", "0",
      "3", "0", "0", "0", "2", "0", "0", "0", "1", "0", "0", "0",
      "0", "0", "0", "0", "1", "2", "3", "4", "ip6", "arpa"].map asciiLabel) := by decide

/-- Rejections: a pointer into padding, a forward pointer and a self pointer
are not previously completed name occurrences (RFC 1035 section 4.1.4). -/
example : ([readLabels [192, 0] [] 2 0,
    readLabels [192, 2, 0] [] 3 0,
    readLabels (compressionDiagram ++ [192, 19]) [] 95 93].all
      fun r => match r with
        | .error .pointerNotPrior => true
        | _ => false) = true := by decide +kernel

/-- Rejections: reserved label tags and missing label bytes
(RFC 1035 section 3.1 and RFC 6891 section 5). -/
example : (match readLabels [64, 0] [] 2 0, readLabels [128, 0] [] 2 0,
    readLabels [3, 65] [] 2 0 with
    | .error .extendedLabelType, .error .reservedLabelType, .error .nameOutOfBounds => true
    | _, _, _ => false) = true := by decide +kernel

/-- Both decoding profiles stop at the extended label. -/
example : ([decodeWith false binaryLabelQuery, decodeWith true binaryLabelQuery].all
      fun r => match r with
        | .error .extendedLabelType => true
        | _ => false) = true := by decide +kernel

/-- A forwarder that passes every octet string passes binary labels
(RFC 6891 section 5). -/
example : ¬ ForwarderNoBinaryLabels (fun _ => True) := by
  intro h
  have places : placesBinaryLabel binaryLabelQuery = true := by decide +kernel
  have passed := h binaryLabelQuery trivial
  rw [places] at passed
  cases passed

example : ([decodeWith false optThenBinaryLabel, decodeWith true optThenBinaryLabel].all
      fun r => match r with
        | .error .optOutsideAdditional => true
        | _ => false) = true ∧
    placesBinaryLabel optThenBinaryLabel = true := by decide +kernel

/-- A forwarder that passes only that message passes a binary label. -/
example : ¬ ForwarderNoBinaryLabels (fun b => b = optThenBinaryLabel) := by
  intro h
  have places : placesBinaryLabel optThenBinaryLabel = true := by decide +kernel
  have passed := h optThenBinaryLabel rfl
  rw [places] at passed
  cases passed

example : ([decodeWith false soaPointerThenBinaryLabel,
      decodeWith true soaPointerThenBinaryLabel].all
      fun r => match r with
        | .error .pointerNotPrior => true
        | _ => false) = true ∧
    placesBinaryLabel soaPointerThenBinaryLabel = true := by decide +kernel

example : (match decodeWith false extendedLabelQuery with
      | .error .extendedLabelType => true
      | _ => false) = true ∧
    placesBinaryLabel extendedLabelQuery = false := by decide +kernel

example : Valid abcQuery ∧ ForwarderNoBinaryLabels (fun b => b = abcQuery) := by
  constructor
  · have decodes : (match decode abcQuery with
        | .ok _ => true
        | .error _ => false) = true := by decide +kernel
    cases hd : decode abcQuery with
    | ok m => exact ⟨m, hd⟩
    | error e => simp [hd] at decodes
  · intro b passed
    subst passed
    decide +kernel

/-- A forwarder that passes every valid message meets the rule, so it can
also meet `MiddleboxUdpLimit` (RFC 6891 sections 5 and 6.2.6). -/
example : ForwarderNoBinaryLabels Valid := fun _ => placesBinaryLabel_eq_false_of_valid

example : ∃ passes limit, MiddleboxUdpLimit passes limit ∧ ForwarderNoBinaryLabels passes :=
  ⟨Valid, 513, ⟨by decide, fun _ hv _ => hv⟩, fun _ => placesBinaryLabel_eq_false_of_valid⟩

example : (match decodeWith false pointerToHeaderBinaryLabel with
      | .error .pointerNotPrior => true
      | _ => false) = true ∧
    placesBinaryLabel pointerToHeaderBinaryLabel = true ∧
    placesBinaryLabel pointerToRDataBinaryLabel = true := by decide +kernel

/-- A pointer loop (a question name pointing to itself) ends the walk
without a binary label. -/
example : placesBinaryLabel [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 192, 12, 0, 1, 0, 1] = false := by
  decide +kernel

/-- Four maximum labels exceed the 255-octet name limit. -/
example : (match decodeName ((List.replicate 4 (63 :: List.replicate 63 97)).flatten ++ [0])
    [] 257 0 with
    | .error .nameTooLong => true
    | _ => false) = true := by decide +kernel

/-- TCP framing retains both split prefixes and incomplete bodies. -/
example : deframe [0] = ([], [0]) ∧
    deframe [0, 3, 1, 2] = ([], [0, 3, 1, 2]) ∧
    deframe [0, 1, 42, 0, 2, 43, 44] = ([[42], [43, 44]], []) := by decide +kernel

/-- RFC 1035 4.1.1: a query sets no RCODE; a response may carry 0-5 and
YXDOMAIN. -/
example : Rcode.baseLimit false = Rcode.noError ∧ Rcode.baseLimit true = Rcode.yxDomain := by
  decide

/-- "the first is for 'foo.example' (which results in an NXDOMAIN) and the
second for 'bar.foo.example'": the entry covers both, in its class, for any
type. "If the first request is for 'bar.foo.example' and the second for
'baz.foo.example', then the first NXDOMAIN response won't tell anything
about 'baz.foo.example'": a name beside the denied one is not covered, nor
is the denied name's parent. -/
example :
    fooDenied.Covers ⟨fooExample, 1, 1⟩ ∧
    fooDenied.Covers ⟨asciiLabel "bar" :: fooExample, 28, 1⟩ ∧
    fooDenied.Covers ⟨[asciiLabel "BAR", asciiLabel "Foo", asciiLabel "EXAMPLE"], 1, 1⟩ ∧
    ¬ fooDenied.Covers ⟨asciiLabel "bar" :: fooExample, 1, 3⟩ ∧
    ¬ ({ fooDenied with name := asciiLabel "bar" :: fooExample } : NegativeEntry).Covers
        ⟨asciiLabel "baz" :: fooExample, 1, 1⟩ ∧
    ¬ fooDenied.Covers ⟨[asciiLabel "example"], 1, 1⟩ := by
  simp only [NegativeEntry.Covers, Name.AtOrBelow, fooDenied, fooExample]
  decide +kernel

/-- RFC 2308 5: a NODATA entry answers only its own <QNAME, QTYPE, QCLASS>. -/
example :
    ({ fooDenied with denial := .noData 28 } : NegativeEntry).Covers ⟨fooExample, 28, 1⟩ ∧
    ¬ ({ fooDenied with denial := .noData 28 } : NegativeEntry).Covers ⟨fooExample, 1, 1⟩ ∧
    ¬ ({ fooDenied with denial := .noData 28 } : NegativeEntry).Covers
        ⟨asciiLabel "bar" :: fooExample, 28, 1⟩ := by
  simp only [NegativeEntry.Covers, Name.Equiv, fooDenied, fooExample]
  decide +kernel

/-- RFC 2308 7.1 and 7.2: five minutes is the longest a failure or a dead
server is remembered; a server is not deemed dead before 120 seconds without
a transport indication. -/
example :
    ServerFailureCache [⟨[192, 0, 2, 1], some ⟨fooExample, 1, 1⟩, 10, 310⟩] ∧
    ¬ ServerFailureCache [⟨[192, 0, 2, 1], some ⟨fooExample, 1, 1⟩, 10, 311⟩] ∧
    ¬ ServerFailureCache [⟨[192, 0, 2, 1], none, 10, 310⟩] ∧
    DeadServerIndication 120 false ∧ ¬ DeadServerIndication 119 false ∧
    DeadServerIndication 0 true := by
  simp [ServerFailureCache, DeadServerIndication]

example :
    ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 1], 53⟩ ⟨[192, 0, 2, 9], 40000⟩ stubQuery stubReply ∧
    ¬ ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 2], 53⟩ ⟨[192, 0, 2, 9], 40000⟩ stubQuery stubReply ∧
    ¬ ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 1], 53⟩ ⟨[192, 0, 2, 9], 40001⟩ stubQuery stubReply ∧
    ¬ ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 1], 53⟩ ⟨[192, 0, 2, 9], 40000⟩ stubQuery
      { stubReply with question := [] } := by
  simp only [ResolverResponseMatches, Pairwise₂, QuestionMatches, Name.Equiv, stubQuery,
    stubReply, fooExample]
  decide +kernel

/-- RFC 5452 9.2: 53 and 1024 up are query source ports, 54-1023 are not;
two outstanding queries do not share one. -/
example : QueryPortRange 53 ∧ QueryPortRange 1024 ∧ ¬ QueryPortRange 1023 ∧ ¬ QueryPortRange 0 ∧
    OutstandingPortsDiffer [⟨[192, 0, 2, 9], 40000⟩, ⟨[192, 0, 2, 9], 40001⟩] ∧
    ¬ OutstandingPortsDiffer [⟨[192, 0, 2, 9], 40000⟩, ⟨[192, 0, 2, 8], 40000⟩] := by
  unfold QueryPortRange OutstandingPortsDiffer
  decide

end RfcExamples
#print axioms readFrame_deframe

/-- RFC 1035 4.2.2: two pipelined frames and a split third prefix. -/
example : deframe (tcpFrame [7] ++ tcpFrame [8, 9] ++ [0]) = ([[7], [8, 9]], [0]) := by
  decide +kernel

/-- The length prefix counts the body only, not its own two octets. -/
example : frameOf [1, 2, 3] = some [0, 3, 1, 2, 3] ∧ frameOf [1, 2, 3] ≠ some [0, 5, 1, 2, 3] := by
  decide

end Dns

end

section

namespace Dns.Resolver
open TimersSpec
example : RttSampleOk [0] none 700 (some 700) := fun s hs => by
  cases hs
  exact .inr ⟨0, rfl, rfl⟩

end Dns.Resolver

end

section

namespace Dns.Satisfiable
open Dns.Encode Dns.Run Dns.Resolver
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
theorem fromZone {r : Message} {qn : Question}
    (h : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 → ∃ a ∈ configured, SameRR a x) :
    ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 →
      (∃ a ∈ configured, SameRR a x) ∨ (∃ d ∈ configured, CnameSynthesizable d x) :=
  fun x hx he hc => Or.inl (h x hx he hc)

end Dns.Satisfiable

end

section

namespace Dns.AuditWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
/-! ### A later DNAME overflow gives the chain's RCODE

RFC 6672 2.2: a substitution longer than 255 octets gives YXDOMAIN. RFC
6604 3: the RCODE of a chain is that of its last name. When the name a
DNAME redirects reaches a second DNAME whose substitution overflows, the
earlier step keeps its DNAME and synthesized CNAME and the response is
YXDOMAIN; a YXDOMAIN with no such later DNAME still fails. -/

theorem wireLength_cons (l : Label) (ls : Name) : Name.wireLength (l :: ls) = l.length + 1 + Name.wireLength ls := rfl

end Dns.AuditWitnesses

end

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
/-- The capped server answers the forwarder's query with a reply within 1232
octets: `ServedOk` holds. -/
theorem capped_served : ServedOk capped f2 := by
  have hd : decodeWith capped.opq f2.query = .ok qf' := decT_qf'
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  obtain ⟨ht, ha, htcp, -, -⟩ := served_f2.2.2.2 rs rd rb h
  simp only [f2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨ht, ha, htcp, fun err he => ?_, fun q hq => ?_⟩
  · rw [hd] at he
    cases he
  · rw [hd] at hq
    cases hq
    rw [show responderLimit capped f2.on qf' = 1232 from capped_limit]
    exact ⟨rf', some (b rf'), rf', tr_qf'_1232, adResponseRule_of_ad_false _ rfl,
      responderFull_of rfl (by unfold RecursionResponseRules; decide)
        (aaOnly_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete; decide)
        (axfrAnswerOk_of_not (by decide))
        (additional_of (by decide)) (fun h => absurd h (by decide))
        (zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide))
        (wildcard_of rfl (by decide) (by decide) (by decide) (by decide))
        (negSoa_of_not (by decide)
          (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c)))
        (by decide)⟩

/-- RFC 8906 3.1.4: NOTIMP is the reply the world's server (which implements
only QUERY) owes octets with OPCODE 15 that do not decode. -/
theorem notImp_opcode15 : UndecodedReply Satisfiable.responder opcode15 rNotImp := by
  refine ⟨fun h => absurd h (by decide +kernel), fun _ => ?_⟩
  refine ⟨by decide, by decide, undecoded_opcode15, rfl, by decide, by decide, by decide,
    by decide, ?_, ?_, ?_, ?_, sr_rNotImp⟩
  · intro qs _
    exact Or.inr (Or.inr ⟨by decide, rfl⟩)
  · intro hc
    exact absurd hc (by decide +kernel)
  · intro qo hqo
    have hn : recoveredOpt Satisfiable.responder.opq opcode15 = none := by decide +kernel
    rw [hn] at hqo
    cases hqo
  · intro _ _
    rfl

/-! ## The TCP idle period -/

/-- RFC 7766 6.2.3: with a 30-second idle period, a connection whose last
whole message came 30 seconds ago is closed, and one whose last came under 30
seconds ago may stay open. -/
theorem idle_closed :
    ServerIdleTimeoutRecommended 30000 0 30000 false ∧
    ServerIdleTimeoutRecommended 30000 1000 30999 true := by
  refine ⟨fun _ => rfl, fun h => absurd h (by decide)⟩

/-- RFC 7766 6.2.3 and 6.2.4: a connection held open an hour after its last
whole message, with a 30-second idle period, fails
`ServerIdleTimeoutRecommended`. -/
theorem idle_held : ¬ ServerIdleTimeoutRecommended 30000 0 3600000 true := by
  intro h
  exact absurd (h (by decide)) (by decide)

/-- The same refusal to the standard A query for `gone.ex.` fails
`ResponderFullOk`: the zone does not hold the name and has no wildcard for
it, so the per-zone rules ask NXDOMAIN with AA set (`ZoneWildcardRules`). -/
theorem refused_standard_rejected : ¬ ResponderFullOk Satisfiable.responder qAGone rRefGone := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := ((hz.2.1 ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) ⟨by decide, fun h => absurd h.1 (not_parentDsAt_of_type (by decide))⟩).2.1
    gone_absent gone_no_dname).2.2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-- SERVFAIL claiming authority (AA set) to the same query is no server
failure in the sense of `ServerFailure`, and the per-zone rules then ask
NXDOMAIN: it fails `ResponderFullOk`. -/
theorem server_failure_aa_rejected : ¬ ResponderFullOk Satisfiable.responder qAGone rFailAaGone := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨_, ha, _⟩ => by simp at ha) (zone, 1, configured) (by simp [Satisfiable.responder])
  have hnx := ((hz.2.1 ⟨Dns.AuditWitnesses.goneN, 1, 1⟩ (by simp) rfl Dns.AuditWitnesses.goneN
    (.question _ rfl) ⟨by decide, fun h => absurd h.1 (not_parentDsAt_of_type (by decide))⟩).2.1
    gone_absent gone_no_dname).2.2.2.2
    (fun ⟨src, hw⟩ => no_wildcard _ _ hw)
  exact absurd hnx.1 (by decide)

/-- The three answer rules of a zone that holds none of the question names,
for an answer without CNAME RRs. -/
theorem triple_outside {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {q r : Message} {P : Prop}
    (hzs : ZoneStructure z cls conf) (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (hout : ∀ qn ∈ q.question, ¬ z.Contains qn.qname) :
    ZoneAnswerComplete z cls conf q r P ∧ ZoneWildcardRules z cls conf q r P ∧
      NegativeSoaTtl z conf q r P :=
  triple_unreached hzs fun qn hqn _ _ han hc =>
    hout qn hqn ((contains_congr (answerName_no_cname hno han)).mp hc)

/-- RFC 4035 3.1.4.1, DS present: a server for the parent and the child
answers the DS query at `sub.ex.` with the parent's DS RRset, NOERROR, AA
set: `ResponderFullOk` holds. -/
theorem ds_present_ok : ResponderFullOk (respTwo configuredPDs) qDs rDsYes := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  have hr := reach_sub (q := qDs) (r := rDsYes) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qDs _) ds_at_cut
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    refine ⟨h1, h2, h3, ?_⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    exact ⟨by decide, fun _ => rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · obtain ⟨h1, h2, h3⟩ := triple_at_apex (P := ParentDsAt _ qDs _) zoneStructureC
      (parentDs_two _ _ ⟨dsQ, by simp, rfl, rfl⟩) rfl hr
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

/-- The child's NODATA instead (its own SOA, no DS) from the server that also
holds the parent's DS RRset fails `ResponderFullOk`: the parent's rules ask
for the DS RR (`DsAtCutRules`). -/
theorem ds_present_child_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredPDs) (by simp [respTwo])
  obtain ⟨x, hx, -⟩ := (hz.2.2.2 dsQ (by simp) rfl rfl subExN (.question _ rfl) subExN (by simp)
    rfl).2.2.1 (dsAt subExN) (by simp) rfl rfl rfl
  simp at hx

/-- RFC 4035 3.1.4.1 and RFC 2308 3, DS absent: a server for the parent
(holding no DS RR for `sub.ex.`) and the child answers NODATA with the
parent's SOA at its negative TTL: `ResponderFullOk` holds. -/
theorem ds_absent_parent_soa_ok : ResponderFullOk (respTwo configuredP) qDs rDsParentNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  have hr := reach_sub (q := qDs) (r := rDsParentNo) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qDs _) zoneStructureP
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    refine ⟨h1, h2, h3, ?_⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    refine ⟨by decide, fun _ => rfl, fun a ha _ ht _ => ?_, fun _ s hs ht _ _ => ?_⟩
    · simp [configuredP] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    · simp [configuredP] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
      exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, by decide, by decide⟩
  · obtain ⟨h1, h2, h3⟩ := triple_at_apex (P := ParentDsAt _ qDs _) zoneStructureC
      (parentDs_two _ _ ⟨dsQ, by simp, rfl, rfl⟩) rfl hr
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

/-- The child's NODATA (its own SOA) from a server that also holds the parent
fails `ResponderFullOk`: the parent's zone governs the negative SOA at its
cut (`DsAtCutRules`). -/
theorem ds_absent_child_soa_rejected : ¬ ResponderFullOk (respTwo configuredP) qDs rDsChildNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneP, 1, configuredP) (by simp [respTwo])
  have hnone : ¬ ∃ a ∈ configuredP, a.rclass = 1 ∧ a.type.val = 43 ∧ Name.Equiv a.name subExN := by
    decide
  obtain ⟨_, _, _, _, _, _, _, -, sent, hsent, hsame, -⟩ :=
    (hz.2.2.2 dsQ (by simp) rfl rfl subExN (.question _ rfl) subExN (by simp) rfl).2.2.2 hnone soaRR
      (by simp) rfl rfl rfl
  simp at hsent
  subst hsent
  revert hsame
  decide

/-- RFC 4035 3.1.4.1, child only: a server for the child alone answers the
DS query at its origin with an authoritative NODATA and the child's SOA:
`ResponderFullOk` holds. -/
theorem ds_child_only_ok : ResponderFullOk respChild qDs rDsChildNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respChild; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  intro z hz
  simp only [respChild, List.mem_singleton] at hz
  subst hz
  refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
    (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl)
  intro source hs ht _ _ _
  simp [configuredC] at hs
  rcases hs with rfl | rfl | rfl <;> simp [RRType.soa] at ht
  exact ⟨_, _, _, _, _, _, _, rfl, soaCSent, by simp, by decide, by decide⟩

/-- The parent's NODATA (the parent's SOA) from a server for the child alone
fails `ResponderFullOk`: the child's negative answer carries the child's SOA
(`NegativeSoaTtl`). -/
theorem ds_child_only_parent_soa_rejected : ¬ ResponderFullOk respChild qDs rDsParentNo := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredC) (by simp [respChild])
  have hnot : ¬ ParentDsAt respChild.zones qDs (zoneC, 1, configuredC) := by
    rintro ⟨-, p, hp, -, c, hc, -⟩
    simp [respChild] at hp
    subst hp
    simp at hc
  have hnt : ¬ TerminalAnswer qDs rDsParentNo soaC.rclass := by
    intro ht
    obtain ⟨r, hr, -⟩ := ht dsQ (by simp) (Or.inl rfl)
    simp at hr
  obtain ⟨_, _, _, _, _, _, _, -, sent, hsent, hsame, -⟩ :=
    hz.2.2.1 soaC (by simp) rfl rfl (Or.inr ⟨by decide, hnt⟩)
      ⟨dsQ, by simp, Or.inl rfl, subExN, .question _ rfl, ⟨by decide, fun ⟨hp, _⟩ => hnot hp⟩,
        fun ⟨c, hc, _⟩ => by simp at hc⟩
  simp at hsent
  subst hsent
  revert hsame
  decide

/-- An ordinary query at the child's apex (`sub.ex. SOA`) from a server for
the parent and the child: the child answers it with its SOA, NOERROR, AA set;
`ResponderFullOk` holds. The DS rule changes nothing for other QTYPEs. -/
theorem child_apex_ok : ResponderFullOk (respTwo configuredPDs) qSoaC rSoaC := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwo; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_no_cname (by decide))
  have hr := reach_sub (q := qSoaC) (r := rSoaC) rfl (by decide)
  intro z hz
  simp only [respTwo, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (P := ParentDsAt _ qSoaC _) ds_at_cut
      (fun qn hqn c n han => below_of_eqv' (hr qn hqn c n han))
    exact ⟨h1, h2, h3, dsAtCutRules_of_type (by decide)⟩
  · refine servedZoneRules_of (triple_inside zoneStructureC rfl (by decide) configuredC_no_cname
      (by decide) rfl (by decide) (by decide) (by decide) ?_) (dsAtCutRules_of_no_cuts rfl)
    intro source _ _ _ hneg
    rcases hneg with h | ⟨-, hnt⟩
    · exact absurd h (by decide)
    · exact absurd (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) _) hnt

/-- The parent's referral to the child (AA clear, the delegation's NS in the
authority section) from the server that also serves the child fails
`ResponderFullOk`: the child answers its own apex with AA set
(`ZoneAnswerComplete`). -/
theorem child_apex_referral_rejected : ¬ ResponderFullOk (respTwo configuredPDs) qSoaC rSoaCReferral := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredC) (by simp [respTwo])
  have haa := hz.1.2.1 (Or.inl (by decide)) ⟨soaCQ, by simp, by decide, rfl⟩
  simp at haa

/-- RFC 4035 3.1.4.1 along a CNAME of the child, DS present: the answer to
`x.sub.ex. DS` is the child's CNAME, then the parent's DS RRset at the cut:
`ResponderFullOk` holds. -/
theorem alias_ds_present_ok : ResponderFullOk (respTwoX configuredPDs) qX rXDs := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwoX; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_one (c := cnX) (by decide) rfl (by unfold Name.Equiv; decide))
  have hans : ∀ r ∈ rXDs.answer, r.type.val = RRType.cname → r = cnX := by decide
  intro z hz
  simp only [respTwoX, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (q := qX) (r := rXDs) (P := ParentDsAt _ qX _) ds_at_cut fun qn hqn c n han => by
      simp at hqn; subst hqn
      rcases reach_x hans han with h | h
      · exact below_trans' (below_of_eqv' h) (by decide)
      · exact below_of_eqv' h
    refine ⟨h1, h2, h3, ?_⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    exact ⟨by decide, fun _ => rfl, by decide, fun hn => absurd ⟨dsAt subExN, by simp, rfl, rfl, rfl⟩ hn⟩
  · obtain ⟨h1, h2, h3⟩ := child_alias (q := qX) (r := rXDs) (P := ParentDsAt _ qX _) rfl
      (parentDs_twoX _ ⟨xQ, by simp, rfl, rfl⟩) (by simp) hans (by decide) rfl (by decide)
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

/-- Along the same CNAME, DS absent: the CNAME, then NODATA with the
parent's SOA: `ResponderFullOk` holds. -/
theorem alias_ds_absent_parent_soa_ok : ResponderFullOk (respTwoX configuredP) qX rXNo := by
  refine full_of _ rfl rfl rfl rfl (by unfold RecursionResponseRules; decide)
    (aa_of (by decide) (by decide)) (by unfold AnswerRRSetsComplete respTwoX; decide)
    (axfrAnswerOk_of_not (by decide)) (addrs_of (by decide)) ?_
    (cnameLoopSignalled_of_one (c := cnX) (by decide) rfl (by unfold Name.Equiv; decide))
  have hans : ∀ r ∈ rXNo.answer, r.type.val = RRType.cname → r = cnX := by decide
  intro z hz
  simp only [respTwoX, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := parent_unreached (q := qX) (r := rXNo) (P := ParentDsAt _ qX _) zoneStructureP fun qn hqn c n han => by
      simp at hqn; subst hqn
      rcases reach_x hans han with h | h
      · exact below_trans' (below_of_eqv' h) (by decide)
      · exact below_of_eqv' h
    refine ⟨h1, h2, h3, ?_⟩
    intro qn hqn _ _ n han c hc _
    simp at hqn hc
    subst hqn hc
    refine ⟨by decide, fun _ => rfl, fun a ha _ ht _ => ?_, fun _ s hs ht _ _ => ?_⟩
    · simp [configuredP] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at ht
    · simp [configuredP] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp [RRType.soa] at ht
      exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, by decide, by decide⟩
  · obtain ⟨h1, h2, h3⟩ := child_alias (q := qX) (r := rXNo) (P := ParentDsAt _ qX _) rfl
      (parentDs_twoX _ ⟨xQ, by simp, rfl, rfl⟩) (by simp) hans (by decide) rfl (by decide)
    exact ⟨h1, h2, h3, dsAtCutRules_of_no_cuts rfl⟩

/-- The parent's DS RRset without the child's CNAME fails `ResponderFullOk`:
the child keeps its rules at `x.sub.ex.`, whose CNAME must be copied
(`ZoneAnswerComplete`, RFC 1034 4.3.2 step 3a). -/
theorem alias_no_cname_rejected : ¬ ResponderFullOk (respTwoX configuredPDs) qX rXNoCname := by
  intro h
  have hz := h.2.2.2.2.2.2.1 rfl (by decide) (fun o ho => by simp [Message.opt?] at ho)
    (fun ⟨⟨qn, hqn, ht⟩, _⟩ => by simp at hqn; subst hqn; revert ht; decide)
    (fun ⟨hr, _⟩ => absurd hr (by decide)) (zoneC, 1, configuredCX) (by simp [respTwoX])
  obtain ⟨x, hx, hs⟩ := hz.1.2.2.2.1 (Or.inl (by decide)) xQ (by simp) (Or.inl rfl) (by decide) (by decide)
    xSubN (.question _ rfl) ⟨by decide, fun ⟨_, he⟩ => absurd he (by decide)⟩ cnX (by simp) rfl rfl rfl
    (fun hb => absurd hb.1 (by decide))
  simp at hx
  subst hx
  revert hs
  decide


section BesideCname
open Dns.AuditWitnesses
/-- The RRSIG query at the alias `an.ex.` answered NOERROR with the RRSIG
alone meets `ZoneAnswerComplete` and `ZoneWildcardRules`. -/
theorem beside_node_ok :
    ZoneAnswerComplete zone 1 zdataSig qSigAn rSigAn ∧
    ZoneWildcardRules zone 1 zdataSig qSigAn rSigAn := by
  have hno : ∀ x ∈ rSigAn.answer, x.type.val ≠ RRType.cname := by decide
  have hb : ∀ n, Name.Equiv n anN → BesideCnameAnswers 1 zdataSig 46 n :=
    fun _ heq => ⟨by decide, anSig, by simp, rfl, heq.symm, rfl⟩
  constructor
  · refine ⟨zsSig, by decide, fun _ _ _ _ _ _ _ _ => by decide, ?_, ?_, ?_⟩
    · intro _ qn hqn _ _ _ n han _ _ _ _ _ _ hnb
      simp at hqn; subst hqn
      exact absurd (hb n (answerName_no_cname hno han)) hnb
    · intro _ qn hqn _ n han _ _ a ha _ hanm hsel
      simp at hqn; subst hqn
      have h1 : Name.Equiv a.name anN := hanm.trans (answerName_no_cname hno han)
      simp [zdataSig] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd h1 (by decide)
        | exact absurd hsel (by decide)
        | exact ⟨anSig, by simp, sameRR_refl _⟩
    · intro _ _ _ _ _ _ _ _ x hx _ _
      simp at hx; subst hx; decide
  · intro qn hqn _ n han _
    simp at hqn; subst hqn
    have heq := answerName_no_cname hno han
    have hex : zone.NameExists 1 zdataSig n := (nameExists_congr heq).mpr (by decide)
    refine ⟨fun hne => absurd hex hne, fun hne => absurd hex hne,
      fun _ => ⟨fun _ => by decide, fun x hx _ _ => ?_⟩⟩
    simp at hx; subst hx; exact Or.inl ⟨anSig, by simp, sameRR_refl _⟩

/-- Copying the alias's CNAME beside its RRSIG (and following it to NODATA at
`www.ex.`), or following the CNAME without the RRSIG, fails
`ZoneAnswerComplete`. -/
theorem beside_node_cname_rejected :
    ¬ ZoneAnswerComplete zone 1 zdataSig qSigAn rSigAnCname ∧
    ¬ ZoneAnswerComplete zone 1 zdataSig qSigAn rSigAnFollowed := by
  have hb : BesideCnameAnswers 1 zdataSig 46 anN := ⟨by decide, anSig, by simp, rfl, rfl, rfl⟩
  constructor
  · intro h
    exact h.2.2.2.2.2 (Or.inl rfl) sigAnQ (by simp) (Or.inl rfl) anN (.question _ rfl) (by decide) hb
      anCnameWww (by simp) rfl rfl rfl
  · intro h
    obtain ⟨x, hx, hs⟩ := h.2.2.2.2.1 rfl sigAnQ (by simp) (Or.inl rfl) anN (.question _ rfl)
      (by decide) (Or.inr (Or.inr (Or.inr hb))) anSig (by simp) rfl rfl (Or.inl rfl)
    simp at hx
    subst hx
    revert hs
    decide

/-- The RRSIG query at `foo.w.ex.`, which `*.w.ex.` covers, answered NOERROR
with the wildcard's RRSIG alone (owner `foo.w.ex.`) meets
`ZoneWildcardRules`. -/
theorem beside_wildcard_ok : ZoneWildcardRules zone 1 wcSigData qSigWc rSigWc := by
  have hno : ∀ x ∈ rSigWc.answer, x.type.val ≠ RRType.cname := by decide
  have hnd : ∀ d ∈ wcSigData, d.type.val ≠ 39 := by decide
  have hb : ∀ src, Name.Equiv src wcCnameOwnerN → BesideCnameAnswers 1 wcSigData 46 src :=
    fun _ h => ⟨by decide, wcSig, by simp, rfl, h.symm, rfl⟩
  intro qn hqn _ n han _
  simp at hqn; subst hqn
  have heq := answerName_no_cname hno han
  have hne : ¬ zone.NameExists 1 wcSigData n :=
    fun h => absurd ((nameExists_congr heq).mp h) (by decide)
  have hsrc := wc_src_of (conf := wcSigData) heq (by decide) (by decide) (by decide)
  refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
    fun _ _ => ⟨fun _ => by decide, ?_, fun _ _ _ _ x hx _ _ => by simp at hx; subst hx; decide,
      fun _ _ h => absurd h (by decide), fun hno' => absurd ⟨_, hsrc⟩ hno'⟩,
    fun hex => absurd hex hne⟩
  intro src hs _ a ha _ hanm _ hnb
  have hse := wc_src_equiv wcSig_star heq hs
  have h1 : Name.Equiv a.name wcCnameOwnerN := hanm.trans hse
  simp [wcSigData] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd h1 (by decide)
    | exact absurd (hb src hse) (hnb rfl)
    | exact ⟨{ wcSig with name := wcQueryN }, by simp, ⟨⟨heq.symm, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

/-- Copying the wildcard's CNAME beside its RRSIG fails `ZoneWildcardRules`. -/
theorem beside_wildcard_cname_rejected :
    ¬ ZoneWildcardRules zone 1 wcSigData qSigWc rSigWcCname := by
  intro h
  have hnd : ¬ zone.DnameMatch 1 wcSigData wcQueryN := by
    rintro ⟨d, hd, -, ht, -⟩
    simp [wcSigData] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  exact ((h sigWcQ (by simp) rfl wcQueryN (.question _ rfl) (by decide)).2.1 (by decide) hnd).2.2.1
    _ (wc_src_of rfl (by decide) (by decide) (by decide)) rfl
    ⟨by decide, wcSig, by simp, rfl, by decide, rfl⟩ wcSynthCname (by simp) rfl rfl rfl

end BesideCname
end Dns.ResponderWitnesses

end
