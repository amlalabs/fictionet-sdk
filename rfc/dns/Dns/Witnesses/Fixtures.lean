import Dns.Witnesses.Fixtures.AuditClaude

attribute [-simp] List.reduceReplicate

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
/-- An AXFR query for the world's zone. -/
@[simp] def qAxfr : Message := ⟨hdr 20 false 0 false false 0, [⟨exN, 252, 1⟩], [], [], []⟩

/-! ## The responder's own limit on a reply over UDP -/

/-- The world's server, whose longest reply over UDP has 1232 octets. -/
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
    (had : r.additional = []) (hrc : r.rcode ≠ Rcode.noError) (hop : q.header.opcode.val = 0)
    (hzone : q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
      (∀ o, q.opt? = some o → o.version.val = 0) → ¬ TransferRefusal q r → ¬ ServerFailure r →
      ∀ z ∈ Satisfiable.responder.zones, ServedZoneRules Satisfiable.responder.zones q r z)
    (hlast : RcodeOfLastName Satisfiable.responder.zones [] q r) :
    ResponderFullOk Satisfiable.responder q r := by
  refine ⟨hcd, ⟨false, hra, fun _ _ h => by simp [Satisfiable.responder] at h⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, hzone,
    cnameLoopSignalled_of_no_cname (fun x hx => by rw [han] at hx; cases hx), hlast⟩
  · intro h; rw [haa] at h; cases h
  · refine ⟨(fun a ha => by rw [han] at ha; cases ha), (fun _ _ _ a ha => by rw [han] at ha; cases ha)⟩
  · exact fun _ => Or.inl hrc
  · exact additional_none (by simp [han, hns]) (by simp [Message.additionalRRs, had])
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
    (hadd : AdditionalAddresses (UsableData p.zones p.held) full ∧ AdditionalLocal (UsableData p.zones p.held) full) (hz : ∀ z ∈ p.zones, ServedZoneRules p.zones q full z)
    (hloop : CnameLoopSignalledRecommended q full) (hlast : RcodeOfLastName p.zones p.blocked q full) :
    ResponderFullOk p q full :=
  ⟨hcd, ⟨false, by rw [hra]; exact hrr⟩, haa, ⟨hcomp, haxfr⟩, hadd,
    fun h => by rw [hsup] at h; simp [hop, Opcode.query] at h, fun _ _ _ _ _ => hz, hloop, hlast⟩

theorem aa_of {served : List (Zone × Fin (2 ^ 16))} {r : Message}
    (hq : ∀ q ∈ r.question, ∃ z ∈ served,
      (z.1.Contains q.qname ∨ ∃ c ∈ z.1.cuts, Name.Equiv q.qname c ∧ (q.qtype.val = 43 ∨ q.qtype.val = 47)) ∧
      q.qclass = z.2)
    (ha : ∀ a ∈ r.answer, ∃ z ∈ served, z.1.Contains a.name ∧ a.rclass = z.2) :
    AaOnlyForServedZones served r :=
  fun _ => ⟨hq, fun a h _ => by obtain ⟨z, hz, hc, hcl⟩ := ha a h; exact ⟨z, hz, Or.inl hc, hcl⟩⟩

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
