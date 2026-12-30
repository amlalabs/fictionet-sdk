import Dns.Spec.ProtoSpec

section

/-!
# The RCODE belongs to the last name

A server follows the aliases of the name that was asked for. The RCODE of its reply speaks of the name where that ends. So a reply cannot say
NXDOMAIN or YXDOMAIN when the aliases form a loop: no name of a loop is the last.
-/

namespace Dns.Run

/- RFC text (verbatim):
RFC 6604 3:
      When an xNAME chain is followed, all but the last query cycle
      necessarily had no error.  The RCODE in the ultimate DNS response
      MUST BE set based on the final query cycle leading to that
      response.  If the xNAME chain was terminated by an error, it will
      be that error code.  If the xNAME chain terminated without error,
      it will be zero.
-/
/-- `n` is the last name that the aliases in `answer` lead to: it is reached from the question, and the answer has no CNAME for it. A DNAME that
redirects a name gives it a CNAME too (RFC 6672 3.1).

RFC 6604 does not speak of loops. That a loop has no last name, and so no "final query cycle", is what Fictionet infers from its words. -/
def LastName (qn : Question) (answer : List RR) (n : Name) : Prop :=
  AnswerName qn answer qn.qclass n ∧
    ¬ ∃ c ∈ answer, c.type.val = RRType.cname ∧ c.rclass = qn.qclass ∧ Name.Equiv c.name n

/- RFC text (verbatim):
RFC 1035 4.1.1:
                3               Name Error - Meaningful only for
                                responses from an authoritative name
                                server, this code signifies that the
                                domain name referenced in the query does
                                not exist.
-/
/-- The server may say that the name `n` does not exist: the zone that contains it has no RR at or below it, or the server was told to block it.

A block counts only outside the served zones. RFC 1035 has no blocks, and there the server is no authority for the name, so
`rfc/dns/DEVIATIONS.md` names this. A blocked name in a served zone is answered as the zone answers it: a wildcard or a DNAME above it wins over
the block. -/
def NameMissing (zones : List (Zone × Fin (2 ^ 16) × List RR)) (blocked : List Name) (cls : Fin (2 ^ 16)) (n : Name) : Prop :=
  (∃ z ∈ zones, z.2.1 = cls ∧ z.1.Contains n ∧ ¬ z.1.NameExists z.2.1 z.2.2 n) ∨
    (∃ b ∈ blocked, Name.AtOrBelow n b) ∧ ∀ z ∈ zones, z.2.1 = cls → ¬ Name.AtOrBelow n z.1.origin

/- RFC text (verbatim):
RFC 6672 2.2:
   The domain name can get too long during substitution.  For example,
   suppose the target name of the DNAME RR is 250 octets in length
   (multiple labels), if an incoming QNAME that has a first label over 5
   octets in length, the result would be a name over 255 octets.  If
   this occurs, the server returns an RCODE of YXDOMAIN [RFC2136].
-/
/-- A DNAME of a served zone is above `n`, and the name that it would give is too long. -/
def NameTooLong (zones : List (Zone × Fin (2 ^ 16) × List RR)) (cls : Fin (2 ^ 16)) (n : Name) : Prop :=
  ∃ z ∈ zones, z.2.1 = cls ∧ ∃ d ∈ z.2.2, d.type.val = 39 ∧ Name.AtOrBelow n d.name ∧ ¬ Name.Equiv n d.name ∧
    ∃ target, d.rdata = .fields [] [target] [] ∧ n.dnameSubstitute d.name target = .yxdomain

/-- RFC 6604 3: NXDOMAIN says that the last name does not exist, and YXDOMAIN that it cannot be redirected. -/
def RcodeOfLastName (zones : List (Zone × Fin (2 ^ 16) × List RR)) (blocked : List Name) (q full : Message) : Prop :=
  (full.rcode = Rcode.nxDomain → ∃ qn ∈ q.question, ∃ n, LastName qn full.answer n ∧ NameMissing zones blocked qn.qclass n) ∧
  (full.rcode = Rcode.yxDomain → ∃ qn ∈ q.question, ∃ n, LastName qn full.answer n ∧ NameTooLong zones qn.qclass n)

end Dns.Run

end
