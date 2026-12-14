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
