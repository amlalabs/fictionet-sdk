import DnsObserved
import DnsTrace.Traces.Cloudflare
import DnsTrace.Traces.Real.Cloudflare4
import DnsTrace.Traces.Real.Google3

/-!
# Captured replies under the Observed relation

`UdpAnswerConforms` checks a reply against the RFC relation `ResponseTo`.
`ObservedUdpAnswerConforms allowed` checks it against
`Dns.Observed.ObservedResponseTo allowed`, the RFC relation with exactly the
named relaxations in `allowed` (`protocols/dns/verification/spec/OBSERVED.md`).
With no relaxation it is `UdpAnswerConforms` (`observedUdpAnswerConforms_nil`).

Each reply the RFC relation rejects for a departure in `OBSERVED.md` keeps its
RFC rejection theorem in its trace file. Here it is accepted with exactly its
named relaxation, and rejected with the other one alone.
-/

namespace DnsTrace
open Dns Dns.Observed

instance (q : Message) : Decidable (DdrQuery q) :=
  inferInstanceAs (Decidable (q.question ≠ [] ∧ ∀ qq ∈ q.question, Name.Equiv qq.qname ddrName))

instance (allowed : List Relaxation) (q r : Message) (o : Opt) :
    Decidable (ResponseOpt allowed q r o) :=
  inferInstanceAs (Decidable ((∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧
      o'.dnssecOk = o.dnssecOk) ∨
    (Relaxation.optOmittedForDdr ∈ allowed ∧ DdrQuery q ∧ r.opt? = none)))

instance (allowed : List Relaxation) (o : Opt) (r : Message) :
    Decidable (ResponseVersionRcode allowed o r) :=
  inferInstanceAs (Decidable ((o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers) ∨
    (Relaxation.badversNotSent ∈ allowed ∧ o.version.val ≠ 0 ∧ r.rcode = Rcode.noError)))

instance (allowed : List Relaxation) (q r : Message) :
    Decidable (ObservedResponseTo allowed q r) :=
  inferInstanceAs (Decidable (
    r.header.qr = true ∧ r.header.id = q.header.id ∧
    r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
    ResponseQuestions q.header.opcode r.rcode q.question r.question ∧
    (q.opt? = none → r.opt? = none) ∧
    (∀ o, q.opt? = some o →
      ResponseOpt allowed q r o ∧
      (if StandardQuestionOverflow q then r.rcode = Rcode.formErr
        else ResponseVersionRcode allowed o r)) ∧
    ResponseRRSetRules r ∧
    SenderRules r))

/-- `UdpAnswerConforms` with `ObservedResponseTo allowed` in place of
`ResponseTo`. -/
def ObservedUdpAnswerConforms (allowed : List Relaxation) (qb rb : Bytes) : Prop :=
  ∃ q, decode qb = .ok q ∧
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ObservedResponseTo allowed q r ∧
      UdpResponseFits q rb

instance (allowed : List Relaxation) (qb rb : Bytes) :
    Decidable (ObservedUdpAnswerConforms allowed qb rb) :=
  have : ∀ q, Decidable (∃ r, decode rb = .ok r ∧ Encodes r rb ∧
      ObservedResponseTo allowed q r ∧ UdpResponseFits q rb) := fun q =>
    have : Decidable (UdpResponseFits q rb) :=
      inferInstanceAs (Decidable (rb.length ≤ udpResponseLimit q))
    inferInstance
  inferInstanceAs (Decidable (∃ q, decode qb = .ok q ∧
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ObservedResponseTo allowed q r ∧
      UdpResponseFits q rb))

/-- With no relaxation the observed check is the RFC check. -/
theorem observedUdpAnswerConforms_nil (qb rb : Bytes) :
    ObservedUdpAnswerConforms [] qb rb ↔ UdpAnswerConforms qb rb := by
  simp only [ObservedUdpAnswerConforms, UdpAnswerConforms, observedResponseTo_nil]

/-! ## Google 8.8.8.8: no OPT in the DDR reply (`optOmittedForDdr`) -/

namespace Traces.Real.Google3

/-- RFC 6891 section 7 rejects it: `rgg91_reply`. With `optOmittedForDdr`
it is accepted. -/
theorem rgg91_reply_observed :
    ObservedUdpAnswerConforms [.optOmittedForDdr] rgg91Query rgg91Reply := by decide +kernel

/-- The other relaxation does not accept it. -/
theorem rgg91_reply_not_badversNotSent :
    ¬ ObservedUdpAnswerConforms [.badversNotSent] rgg91Query rgg91Reply := by decide +kernel

end Traces.Real.Google3

/-! ## Cloudflare 1.1.1.1: NOERROR to EDNS version 1 (`badversNotSent`) -/

namespace Traces.Real.Cloudflare4

/-- RFC 6891 section 6.1.3 rejects it: `rcf126_reply`. With `badversNotSent`
it is accepted. -/
theorem rcf126_reply_observed :
    ObservedUdpAnswerConforms [.badversNotSent] rcf126Query rcf126Reply := by decide +kernel

/-- The other relaxation does not accept it. -/
theorem rcf126_reply_not_optOmittedForDdr :
    ¬ ObservedUdpAnswerConforms [.optOmittedForDdr] rcf126Query rcf126Reply := by
  decide +kernel

end Traces.Real.Cloudflare4

namespace Traces.Cloudflare

/-- The 2026-11-18 capture of the same departure: rejected by `cf17_reply`,
accepted with `badversNotSent`. -/
theorem cf17_reply_observed :
    ObservedUdpAnswerConforms [.badversNotSent] cf17Query cf17Reply := by decide +kernel

/-- The other relaxation does not accept it. -/
theorem cf17_reply_not_optOmittedForDdr :
    ¬ ObservedUdpAnswerConforms [.optOmittedForDdr] cf17Query cf17Reply := by decide +kernel

end Traces.Cloudflare

end DnsTrace
