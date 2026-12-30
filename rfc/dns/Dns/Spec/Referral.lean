import Dns.Spec.ProtoSpec

section

/-!
# The referral

A server that holds a zone sends the asker on for a name at or below one of
its cuts: RFC 1034 section 4.3.2 step 3b says what it puts in the reply.
-/

namespace Dns.Run

/- RFC text (verbatim):
RFC 1034 4.3.2:
        b. If a match would take us out of the authoritative data,
           we have a referral.  This happens when we encounter a
           node with NS RRs marking cuts along the bottom of a
           zone.

           Copy the NS RRs for the subzone into the authority
           section of the reply.  Put whatever addresses are
           available into the additional section, using glue RRs
           if the addresses are not available from authoritative
           data or the cache.  Go to step 4.
-/
/-- RFC 1034 4.3.2 step 3b: when the answer reaches a name `n` at or below a cut
`c` of the served zone `z`, the reply is a referral: "Copy the NS RRs for the
subzone into the authority section of the reply", every one of them. Two names
at or below a cut get no referral from `z`:
* the owner of the cut for a DS query, which `z` answers (`DsAtCutRules`, RFC
  4035 3.1.4.1);
* a name at or below the origin of another served zone at or below the cut: the
  search goes on there ("Search the available zones for the zone which is the
  nearest ancestor to QNAME", RFC 1034 4.3.2 step 2).

The addresses are `AdditionalAddresses`. -/
def ReferralRules (zones : List (Zone × Fin (2 ^ 16) × List RR)) (q full : Message)
    (z : Zone × Fin (2 ^ 16) × List RR) : Prop :=
  (full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain ∨ full.rcode = Rcode.yxDomain) →
    ∀ qn ∈ q.question, qn.qclass = z.2.1 → ∀ n, AnswerName qn full.answer z.2.1 n →
      ∀ c ∈ z.1.cuts, Name.AtOrBelow n c → ¬ (qn.qtype.val = 43 ∧ Name.Equiv n c) →
        (¬ ∃ p ∈ zones, p.2.1 = z.2.1 ∧ Name.AtOrBelow n p.1.origin ∧ Name.AtOrBelow p.1.origin c) →
        ∀ r ∈ z.2.2, r.rclass = z.2.1 → r.type.val = RRType.ns → Name.Equiv r.name c →
          ∃ x ∈ full.authority, SameRR x r

end Dns.Run

end
