import DnsProtoSpec

/-!
# Observed DNS responders: named relaxations of the RFC relation

Real responders depart from some RFC requirements (`OBSERVED.md`). This file
names each departure a model of a real peer may need to allow, and states
`ObservedResponseTo`: the RFC relation `ResponseTo` with exactly the clauses
those named relaxations weaken. Each relaxation cites the implementation and
the capture that shows it. With no relaxation the relation is `ResponseTo`
(`observedResponseTo_nil`).

The protocol spec (`DnsProtoSpec`), the engine spec and the engine never
import this file: they state and meet the RFC as written.
-/

namespace Dns.Observed

/-- A named departure from an RFC requirement on responses. -/
inductive Relaxation where
  /-- Google Public DNS 8.8.8.8 answers the DDR query for
  `_dns.resolver.arpa` (RFC 9462 section 4) with no OPT record although the
  query carries one (dig 9.18.39 from AWS us-east-1, 2026-11-19; trace
  `DnsTrace.Traces.Real.Google3.rgg91`). RFC 6891 section 7: "If an OPT
  record is present in a received request, compliant responders MUST include
  an OPT record in their respective responses." Limited to queries for that
  name (`DdrQuery`). -/
  | optOmittedForDdr
  /-- Cloudflare 1.1.1.1 answers a query with EDNS VERSION 1 with RCODE
  NOERROR instead of BADVERS (captures 2026-11-18 and 2026-11-19, AWS
  us-east-1; trace `DnsTrace.Traces.Real.Cloudflare4.rcf126`). RFC 6891
  section 6.1.3: "If a responder does not implement the VERSION level of the
  request, then it MUST respond with RCODE=BADVERS." Limited to the NOERROR
  answer it was seen to give. -/
  | badversNotSent
deriving DecidableEq, Repr

/-- RFC 9462 section 4: the special-use name `_dns.resolver.arpa`. -/
def ddrName : Name :=
  [[0x5f, 0x64, 0x6e, 0x73],
   [0x72, 0x65, 0x73, 0x6f, 0x6c, 0x76, 0x65, 0x72],
   [0x61, 0x72, 0x70, 0x61]]

/-- A query whose question section asks only about `_dns.resolver.arpa`
(names compared without case, RFC 1035 2.3.3). -/
def DdrQuery (q : Message) : Prop :=
  q.question ≠ [] ∧ ∀ qq ∈ q.question, Name.Equiv qq.qname ddrName

/-- RFC 6891 6.1.1 and 7, weakened by `optOmittedForDdr`: a response to a
query with OPT carries a version-0 OPT with the DO bit of the query's OPT `o`
(RFC 3225 section 3), or, under that relaxation, a response
to a DDR query carries none. -/
def ResponseOpt (allowed : List Relaxation) (q r : Message) (o : Opt) : Prop :=
  (∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk) ∨
    (Relaxation.optOmittedForDdr ∈ allowed ∧ DdrQuery q ∧ r.opt? = none)

/-- RFC 6891 6.1.3, weakened by `badversNotSent`: BADVERS exactly for an
unimplemented VERSION, or, under that relaxation, NOERROR for one. -/
def ResponseVersionRcode (allowed : List Relaxation) (o : Opt) (r : Message) : Prop :=
  (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers) ∨
    (Relaxation.badversNotSent ∈ allowed ∧ o.version.val ≠ 0 ∧ r.rcode = Rcode.noError)

/-- `ResponseTo` with the clauses of RFC 6891 6.1.1, 6.1.3 and 7 replaced by
`ResponseOpt` and `ResponseVersionRcode`; every other clause as in
`ResponseTo`. -/
def ObservedResponseTo (allowed : List Relaxation) (q r : Message) : Prop :=
  r.header.qr = true ∧ r.header.id = q.header.id ∧
  r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
  ResponseQuestions q.header.opcode r.rcode q.question r.question ∧
  (q.opt? = none → r.opt? = none) ∧
  (∀ o, q.opt? = some o →
    ResponseOpt allowed q r o ∧
    (if StandardQuestionOverflow q then r.rcode = Rcode.formErr
      else ResponseVersionRcode allowed o r)) ∧
  ResponseRRSetRules r ∧
  SenderRules r

/-- With no relaxation, the observed relation is the RFC relation. -/
theorem observedResponseTo_nil (q r : Message) :
    ObservedResponseTo [] q r ↔ ResponseTo q r := by
  simp [ObservedResponseTo, ResponseTo, ResponseOpt, ResponseVersionRcode]

/-- Relaxations only widen the relation. -/
theorem ObservedResponseTo.mono {allowed allowed' : List Relaxation} {q r : Message}
    (hsub : ∀ x ∈ allowed, x ∈ allowed') (h : ObservedResponseTo allowed q r) :
    ObservedResponseTo allowed' q r := by
  obtain ⟨h1, h2, h3, h4, hq, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, hq, h5, fun o ho => ?_, h7, h8⟩
  obtain ⟨hopt, hv⟩ := h6 o ho
  refine ⟨?_, ?_⟩
  · rcases hopt with h | ⟨hm, hd, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨hsub _ hm, hd, hn⟩
  · split
    · simpa [*] using hv
    · rename_i hov
      simp only [hov, ite_false] at hv
      rcases hv with h | ⟨hm, hn, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨hsub _ hm, hn, he⟩

/-- Every RFC response is an observed response, whatever is allowed. -/
theorem ResponseTo.observed {q r : Message} (allowed : List Relaxation)
    (h : ResponseTo q r) : ObservedResponseTo allowed q r :=
  ObservedResponseTo.mono (fun x hx => by cases hx) ((observedResponseTo_nil q r).mpr h)

#print axioms observedResponseTo_nil
#print axioms ObservedResponseTo.mono

end Dns.Observed
