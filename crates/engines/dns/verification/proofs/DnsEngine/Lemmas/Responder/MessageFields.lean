import Dns.Spec.ProtoSpec
import Dns.Spec.Wire
import FictionetEngineDns

/-! # Parts of the `rfc/dns` message predicates the responder proofs read, by name

`Dns.ResponseTo`, `Dns.Truncation`, `Dns.Truncates`, `Dns.SenderRules`,
`Dns.ResponseRRSetRules`, `Dns.ResponseQuestions`,
`Dns.Zone.NameExists`, `Dns.WildcardSource`, `Dns.CnameChainFrom`, `Dns.CnameSynthesizable`, `Dns.NegativeSoaTtl`,
and `Dns.ZoneAnswerComplete` state their facts as one
conjunction (or disjunction) each. For each: a structure (or inductive) with
one named field per fact, in the spec's order, and an iff with the spec's
form. The iffs come from `mk_iff`; the spec itself is unchanged. -/

namespace DnsResponderSpec

open Dns

/-- The facts of `Dns.ResponseQuestions`, by case. -/
@[mk_iff questionsBy_iff]
inductive QuestionsBy (opcode : Fin 16) (rcode : Nat) (received sent : List Question) : Prop
  | echoed : sent = received → QuestionsBy opcode rcode received sent
  | sublist : opcode.val = 0 → 1 < received.length → sent.Sublist received →
      QuestionsBy opcode rcode received sent
  | dropped : UnsupportedQuestionError opcode rcode → sent = [] →
      QuestionsBy opcode rcode received sent

theorem responseQuestions_iff {opcode : Fin 16} {rcode : Nat} {received sent : List Question} :
    ResponseQuestions opcode rcode received sent ↔ QuestionsBy opcode rcode received sent :=
  (questionsBy_iff opcode rcode received sent).symm

/-- The facts of `Dns.ResponseRRSetRules m`, by name. -/
@[mk_iff rrsetRules_iff]
structure RRSetRules (m : Message) : Prop where
  ttls : ∀ a ∈ m.records, ∀ b ∈ m.records, SameRRSet a b → a.ttlRaw = b.ttlRaw
  no_dup : m.records.Pairwise (fun a b => ¬ SameRR a b)
  answer_sep : ∀ a ∈ m.answer, ∀ b ∈ m.authority ++ m.additionalRRs, ¬ SameRRSet a b
  authority_sep : ∀ a ∈ m.authority, ∀ b ∈ m.additionalRRs, ¬ SameRRSet a b
  no_soa : ∀ r ∈ m.additionalRRs, r.type.val ≠ RRType.soa

theorem responseRRSetRules_iff {m : Message} : ResponseRRSetRules m ↔ RRSetRules m :=
  (rrsetRules_iff m).symm

/-- The facts of `Dns.SenderRules m`, by name. -/
@[mk_iff senderFields_iff]
structure SenderFields (m : Message) : Prop where
  z : m.header.z.val < 4
  rcode : m.rcode ≤ Rcode.baseLimit m.header.qr ∨
    (m.header.qr = true ∧ m.rcode = 9) ∨
    (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome)
  ttl : ∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31
  not_query_only : ∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false
  srv : ∀ r ∈ m.records, r.type.val = 33 → r.rclass.val = RRClass.inet →
    ∃ fixed n, r.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid
  any_class_add : ∀ r ∈ m.additional, (∀ x, r = .rr x → x.rclass.val = RRClass.any → isTsigOrSig0 r = true)
  not_any_class : ∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any
  not_tsig : ∀ r ∈ m.answer ++ m.authority, r.type.val ≠ 250
  tsig_form : ∀ r ∈ m.additionalRRs, r.type.val = 250 → r.rclass.val = RRClass.any ∧ r.ttlRaw.val = 0
  opt_form : ∀ o, m.opt? = some o → o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535
  tsig_last : ∀ pre x post, m.additional = pre ++ x :: post → isTsigOrSig0 x = true → post = []
  one_question : m.header.opcode.val = 0 → m.question.length ≤ 1

theorem senderRules_iff {m : Message} : SenderRules m ↔ SenderFields m :=
  (senderFields_iff m).symm

/-- What `Dns.ResponseTo q r` asks of the reply to a query with OPT record `o`:
an OPT record of VERSION 0 with the query's DO, and BADVERS exactly when
`o`'s VERSION is not 0 (unless the question overflows). -/
@[mk_iff optReply_iff]
structure OptReply (q r : Message) (o : Opt) : Prop where
  echo : ∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk
  badvers : ¬ StandardQuestionOverflow q → (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers)

/-- The facts of `Dns.ResponseTo q r`, by name. -/
@[mk_iff responseFields_iff]
structure ResponseFields (q r : Message) : Prop where
  query : q.header.qr = false
  response : r.header.qr = true
  id : r.header.id = q.header.id
  opcode : r.header.opcode = q.header.opcode
  rd : r.header.rd = q.header.rd
  questions : ResponseQuestions q.header.opcode r.rcode q.question r.question
  overflow : StandardQuestionOverflow q → r.rcode = Rcode.formErr
  no_opt : q.opt? = none → r.opt? = none
  opt : ∀ o, q.opt? = some o → OptReply q r o
  rrsets : ResponseRRSetRules r
  sender : SenderRules r

theorem responseTo_iff {q r : Message} : ResponseTo q r ↔ ResponseFields q r := by
  simp only [ResponseTo, responseFields_iff, optReply_iff]

/-- The OPT record `sent` carries is `full`'s OPT `fo`, up to its options
(the OPT part of `Dns.Truncates`), by name. -/
@[mk_iff optKept_iff]
structure OptKept (full : Message) (o fo : Opt) : Prop where
  full_opt : full.opt? = some fo
  size : o.udpPayloadSize = fo.udpPayloadSize
  rcode : o.extendedRcode = fo.extendedRcode
  version : o.version = fo.version
  dnssec : o.dnssecOk = fo.dnssecOk
  z : o.z = fo.z
  options : o.options.Sublist fo.options

/-- An OPT record kept whole. -/
theorem OptKept.same {full : Message} {o : Opt} (h : full.opt? = some o) : OptKept full o o :=
  { full_opt := h, size := rfl, rcode := rfl, version := rfl, dnssec := rfl, z := rfl,
    options := List.Sublist.refl _ }

/-- The facts of `Dns.Truncates full sent`, by name. -/
@[mk_iff truncatesFields_iff]
structure TruncatesFields (full sent : Message) : Prop where
  header : sent.header = { full.header with tc := sent.header.tc }
  question : sent.question.Sublist full.question
  answer : sent.answer.Sublist full.answer
  authority : sent.authority.Sublist full.authority
  additional : sent.additionalRRs.Sublist full.additionalRRs
  opt : ∀ o, sent.opt? = some o → ∃ fo, OptKept full o fo

theorem truncates_iff {full sent : Message} : Truncates full sent ↔ TruncatesFields full sent := by
  simp only [Truncates, truncatesFields_iff, optKept_iff]

/-- The facts of `Dns.Truncation limit q full fb sent rb`, by name. -/
@[mk_iff truncationFields_iff]
structure TruncationFields (limit : Nat) (q full : Message) (fb : Option Bytes) (sent : Message)
    (rb : Bytes) : Prop where
  full_response : ResponseTo q full
  full_tc : full.header.tc = false
  full_encoding : FullEncoding full fb
  sent_response : ResponseTo q sent
  encodes : Encodes sent rb
  fits : rb.length ≤ limit
  whole : ∀ b, fb = some b → b.length ≤ limit → sent = full
  exceeds : sent.header.tc = true → Exceeds limit (RequiredPart q full)
  truncates : Truncates full sent
  tc_iff : sent.header.tc = true ↔ ∃ r ∈ full.records, NeededInResponse q full r ∧ r ∉ sent.records
  dropped : ∀ r ∈ full.records, r ∉ sent.records →
    (∀ x ∈ sent.records, ¬ SameRRSet x r) ∨ (sent.header.tc = true ∧ NeededInResponse q full r)

theorem truncation_iff {limit : Nat} {q full : Message} {fb : Option Bytes} {sent : Message}
    {rb : Bytes} : Truncation limit q full fb sent rb ↔ TruncationFields limit q full fb sent rb :=
  (truncationFields_iff limit q full fb sent rb).symm

/-- An RR of zone `z`'s data `rs` of CLASS `cls` at or below `n` (the witness
of `Dns.Zone.NameExists`). -/
@[mk_iff nameRow_iff]
structure NameRow (z : Zone) (cls : Fin (2 ^ 16)) (rs : List RR) (n : Name) (r : RR) : Prop where
  mem : r ∈ rs
  rclass : r.rclass = cls
  in_zone : Name.AtOrBelow r.name z.origin
  below : Name.AtOrBelow r.name n

theorem nameExists_iff {z : Zone} {cls : Fin (2 ^ 16)} {rs : List RR} {n : Name} :
    z.NameExists cls rs n ↔ ∃ r, NameRow z cls rs n r := by
  simp only [Zone.NameExists, nameRow_iff]

/-- The facts of `Dns.WildcardSource z cls rs n src`, by name: `k` labels
dropped from `n` give the closest encloser. -/
@[mk_iff wildcardFrom_iff]
structure WildcardFrom (z : Zone) (cls : Fin (2 ^ 16)) (rs : List RR) (n src : Name) (k : Nat) : Prop where
  pos : 0 < k
  le : k ≤ n.length
  encloser : z.NameExists cls rs (n.drop k)
  closest : ∀ j, 0 < j → j < k → ¬ z.NameExists cls rs (n.drop j)
  src_eq : src = wildcardLabel :: n.drop k
  src_exists : z.NameExists cls rs src

/-- The facts of `Dns.WildcardSource`, by name. -/
@[mk_iff wildcardFields_iff]
structure WildcardFields (z : Zone) (cls : Fin (2 ^ 16)) (rs : List RR) (n src : Name) : Prop where
  contains : z.Contains n
  absent : ¬ z.NameExists cls rs n
  closest : ∃ k, WildcardFrom z cls rs n src k

theorem wildcardSource_iff {z : Zone} {cls : Fin (2 ^ 16)} {rs : List RR} {n src : Name} :
    WildcardSource z cls rs n src ↔ WildcardFields z cls rs n src := by
  simp only [WildcardSource, wildcardFields_iff, wildcardFrom_iff]

/-- The first link of a `Dns.CnameChainFrom` chain, by name. -/
@[mk_iff cnameLink_iff]
structure CnameLink (cls : Fin (2 ^ 16)) (start : Name) (r : RR) (rest : List RR) : Prop where
  kind : r.type.val = RRType.cname
  rclass : r.rclass = cls
  owner : Name.Equiv r.name start
  target : ∃ t, r.rdata = .cname t ∧ CnameChainFrom cls t rest

theorem cnameChainFrom_cons {cls : Fin (2 ^ 16)} {start : Name} {r : RR} {rest : List RR} :
    CnameChainFrom cls start (r :: rest) ↔ CnameLink cls start r rest := by
  simp only [CnameChainFrom, cnameLink_iff]

/-- The facts of `Dns.ZoneAnswerComplete z cls rs q full parentDs minimalAny`, by name. -/
@[mk_iff zoneAnswerFields_iff]
structure ZoneAnswerFields (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR) (q full : Message)
    (parentDs : Prop) (minimalAny : Bool := false) : Prop where
  structure_ : ZoneStructure z cls configured
  aa : (full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain ∨ full.rcode = Rcode.yxDomain) →
    (∃ qn ∈ q.question, z.Contains qn.qname ∧ qn.qclass = cls) → full.header.aa = true
  not_denied : ∀ qn ∈ q.question, qn.qclass = cls →
    ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
      (∃ r ∈ configured, r.rclass = cls ∧ Name.AtOrBelow r.name z.origin ∧
        Name.AtOrBelow r.name n) →
      (qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
        (¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name n ∧
          c.type.val = RRType.cname) ∨
        BesideCnameAnswers cls configured qn.qtype.val n) →
      full.rcode ≠ Rcode.nxDomain ∧ full.rcode ≠ Rcode.yxDomain
  cname : (full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain ∨ full.rcode = Rcode.yxDomain) →
    ∀ qn ∈ q.question, (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
      qn.qtype.val ≠ RRType.cname → qn.qtype.val ≠ RRType.any →
      ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
        ∀ c ∈ configured, c.rclass = cls → Name.Equiv c.name n → c.type.val = RRType.cname →
          ¬ BesideCnameAnswers cls configured qn.qtype.val n →
          ∃ x ∈ full.answer, SameRR x c
  complete : full.rcode = Rcode.noError → ∀ qn ∈ q.question,
    (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
    ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
      (qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
        (¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name n ∧
          c.type.val = RRType.cname) ∨
        BesideCnameAnswers cls configured qn.qtype.val n) →
      if minimalAny && qn.qtype.val == RRType.any then
        (∃ a ∈ configured, a.rclass = cls ∧ Name.Equiv a.name n ∧
          QuestionSelectsType qn.qtype.val a.type.val) →
        ∃ t, (∃ a ∈ configured, a.rclass = cls ∧ Name.Equiv a.name n ∧ a.type.val = t) ∧
          ∀ a ∈ configured, a.rclass = cls → Name.Equiv a.name n → a.type.val = t →
            ∃ x ∈ full.answer, SameRR x a
      else
        ∀ a ∈ configured, a.rclass = cls → Name.Equiv a.name n →
          QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ full.answer, SameRR x a
  beside : (full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain) →
    ∀ qn ∈ q.question, (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
      ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
        BesideCnameAnswers cls configured qn.qtype.val n →
        ∀ x ∈ full.answer, x.rclass = cls → Name.Equiv x.name n → x.type.val ≠ RRType.cname

theorem zoneAnswerComplete_iff {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR}
    {q full : Message} {parentDs : Prop} {minimalAny : Bool} :
    ZoneAnswerComplete z cls configured q full parentDs minimalAny ↔
      ZoneAnswerFields z cls configured q full parentDs minimalAny :=
  (zoneAnswerFields_iff z cls configured q full parentDs minimalAny).symm

/-- An NS RR `ns` of `full`'s authority section, required there, of `r`'s
CLASS, whose target owns `r` and is at or below `ns`'s owner (the NS part of
`Dns.InDomainGlue`), by name. -/
@[mk_iff glueNs_iff]
structure GlueNs (q full : Message) (r ns : RR) : Prop where
  mem : ns ∈ full.authority
  required : AuthorityRequired q full ns
  ns_type : ns.type.val = RRType.ns
  rclass : ns.rclass = r.rclass
  target : ∃ t, ns.rdata = .ns t ∧ Name.Equiv r.name t ∧ Name.AtOrBelow t ns.name

/-- The facts of `Dns.InDomainGlue q full r`, by name. -/
@[mk_iff glueFields_iff]
structure GlueFields (q full : Message) (r : RR) : Prop where
  addr : r.type.val = RRType.a ∨ r.type.val = RRType.aaaa
  ns : ∃ ns, GlueNs q full r ns

theorem inDomainGlue_iff {q full : Message} {r : RR} : InDomainGlue q full r ↔ GlueFields q full r := by
  simp only [InDomainGlue, glueFields_iff, glueNs_iff]

/-- An RR `a` of the zone's data `rs`, of CLASS `cls`, owned by `n`, of TYPE
`qt` (the row part of `Dns.BesideCnameAnswers`). -/
@[mk_iff besideRow_iff]
structure BesideRow (cls : Fin (2 ^ 16)) (rs : List RR) (qt : Nat) (n : Name) (a : RR) : Prop where
  mem : a ∈ rs
  rclass : a.rclass = cls
  owner : Name.Equiv a.name n
  type : a.type.val = qt

/-- The facts of `Dns.BesideCnameAnswers cls rs qt n`, by name. -/
@[mk_iff besideFields_iff]
structure BesideFields (cls : Fin (2 ^ 16)) (rs : List RR) (qt : Nat) (n : Name) : Prop where
  kind : BesideCnameType qt
  row : ∃ a, BesideRow cls rs qt n a

theorem besideCnameAnswers_iff {cls : Fin (2 ^ 16)} {rs : List RR} {qt : Nat} {n : Name} :
    BesideCnameAnswers cls rs qt n ↔ BesideFields cls rs qt n := by
  simp only [BesideCnameAnswers, besideFields_iff, besideRow_iff]

/-- A CNAME RR `c` of the zone's data `rs`, of CLASS `cls`, owned by `n` (the
CNAME the rules of `Dns.ZoneAnswerComplete` ask about). -/
@[mk_iff cnameRow_iff]
structure CnameRow (cls : Fin (2 ^ 16)) (rs : List RR) (n : Name) (c : RR) : Prop where
  mem : c ∈ rs
  rclass : c.rclass = cls
  owner : Name.Equiv c.name n
  type : c.type.val = RRType.cname

theorem cnameRow_exists_iff {cls : Fin (2 ^ 16)} {rs : List RR} {n : Name} :
    (∃ c ∈ rs, c.rclass = cls ∧ Name.Equiv c.name n ∧ c.type.val = RRType.cname) ↔
      ∃ c, CnameRow cls rs n c := by
  simp only [cnameRow_iff]

/-- A DNAME RR `d` of zone `z`'s data `rs`, of CLASS `cls`, strictly above
`n` (the witness of `Dns.Zone.DnameMatch`), by name. -/
@[mk_iff dnameRow_iff]
structure DnameRow (z : Zone) (cls : Fin (2 ^ 16)) (rs : List RR) (n : Name) (d : RR) : Prop where
  mem : d ∈ rs
  rclass : d.rclass = cls
  type : d.type.val = 39
  in_zone : Name.AtOrBelow d.name z.origin
  below : Name.AtOrBelow n d.name
  ne : ¬ Name.Equiv n d.name

theorem dnameMatch_iff {z : Zone} {cls : Fin (2 ^ 16)} {rs : List RR} {n : Name} :
    z.DnameMatch cls rs n ↔ ∃ d, DnameRow z cls rs n d := by
  simp only [Zone.DnameMatch, dnameRow_iff]

/-- The DNAME `d`'s target `target` and the CNAME's target `n`, as
`Dns.CnameSynthesizable d c` states them: `c`'s owner, redirected by `d`, is
`n`. -/
@[mk_iff synthTarget_iff]
structure SynthTarget (d c : RR) (target n : Name) : Prop where
  dname_rdata : d.rdata = .fields [] [target] []
  cname_rdata : c.rdata = .cname n
  redirect : ∃ n', c.name.dnameSubstitute d.name target = .redirected n' ∧ Name.Equiv n n'

/-- The facts of `Dns.CnameSynthesizable d c`, by name. -/
@[mk_iff synthFields_iff]
structure SynthFields (d c : RR) : Prop where
  dname : d.type.val = 39
  cname : c.type.val = 5
  rclass : c.rclass = d.rclass
  target : ∃ target n, SynthTarget d c target n

theorem cnameSynthesizable_iff {d c : RR} : CnameSynthesizable d c ↔ SynthFields d c := by
  simp only [CnameSynthesizable, synthFields_iff, synthTarget_iff]

/-- A CNAME `c` of the answer `ans`, of CLASS `cls`, owned by `n`. -/
@[mk_iff answerCname_iff]
structure AnswerCname (ans : List RR) (cls : Fin (2 ^ 16)) (n : Name) (c : RR) : Prop where
  mem : c ∈ ans
  type : c.type.val = RRType.cname
  rclass : c.rclass = cls
  owner : Name.Equiv c.name n

/-- A reached name `n` of zone `z` (not its origin when `parentDs` exempts
it) at which the answer has no CNAME (the reach part of
`Dns.NegativeSoaTtl`). -/
@[mk_iff negReach_iff]
structure NegReach (z : Zone) (full : Message) (parentDs : Prop) (cls : Fin (2 ^ 16)) (qn : Question)
    (n : Name) : Prop where
  answer : AnswerName qn full.answer cls n
  inside : z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)
  no_cname : ¬ ∃ c, AnswerCname full.answer cls n c

/-- A question of `q` of CLASS `cls` (or ANY) with a reached name of zone
`z` that ends without a CNAME. -/
@[mk_iff negAsked_iff]
structure NegAsked (z : Zone) (q full : Message) (parentDs : Prop) (cls : Fin (2 ^ 16)) (qn : Question) :
    Prop where
  mem : qn ∈ q.question
  qclass : qn.qclass = cls ∨ qn.qclass.val = RRClass.any
  reach : ∃ n, NegReach z full parentDs cls qn n

/-- The conclusion of `Dns.NegativeSoaTtl` for the SOA `source`: its RDATA,
and a copy of it in the authority section with TTL
`min SOA.TTL (ttlClamp MINIMUM)`. -/
@[mk_iff soaSent_iff]
inductive SoaSent (full : Message) (source : RR) : Prop
  | mk {mname rname : Name} {serial refresh retry expire minimum : Fin (2 ^ 32)}
      (rdata : source.rdata = .soa mname rname serial refresh retry expire minimum)
      (sent : ∃ sent ∈ full.authority, SameRR source sent ∧
        sent.ttlRaw.val = min source.ttl (ttlClamp minimum.val))

theorem negativeSoaTtl_iff {z : Zone} {configured : List RR} {q full : Message} {parentDs : Prop} :
    NegativeSoaTtl z configured q full parentDs ↔
      ∀ source ∈ configured, source.type.val = RRType.soa → Name.Equiv source.name z.origin →
        (full.rcode = Rcode.nxDomain ∨ (full.rcode = Rcode.noError ∧ ¬ TerminalAnswer q full source.rclass)) →
        (∃ qn, NegAsked z q full parentDs source.rclass qn) → SoaSent full source := by
  simp only [NegativeSoaTtl, negAsked_iff, negReach_iff, answerCname_iff, soaSent_iff]

end DnsResponderSpec
