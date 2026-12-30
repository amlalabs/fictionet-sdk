import Dns.Spec.Run
import FictionetEngineDns

/-! # The parts of `Dns.Run.ResponderFullOk` by name

`Dns.Run.ResponderFullOk` states its obligations as one conjunction. Here they
are a structure with one named field per obligation, in the spec's order, and
an iff with the spec's form (from `mk_iff`); the spec itself is unchanged. -/

namespace DnsResponderSpec

open Dns Dns.Run

/-- The obligations of `Dns.Run.ResponderFullOk p q full on`, by name. -/
@[mk_iff fullOkFields_iff]
structure FullOkFields (p : Responder) (q full : Message) (on : Transport := .tcp 0) : Prop where
  cd : CdCopied q full
  recursion : ∃ pursued, RecursionResponseRules p.recursionAvailable pursued q full
  aa : AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full
  answers : AnswerRRSetsComplete p.held q full ∧ AxfrAnswerOk q full
  addresses : AdditionalAddresses (UsableData p.zones p.held) full ∧
    AdditionalLocal (UsableData p.zones p.held) full
  notimp : p.supportedOpcode q.header.opcode = false → ¬ StandardQuestionOverflow q →
    NotImpResponse q full
  zones : q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
    (∀ o, q.opt? = some o → o.version.val = 0) →
    ¬ TransferRefusal q full → ¬ ServerFailure full →
    ∀ z ∈ p.zones, ServedZoneRules p.zones q full z ((on == .udp) && p.minimalAnyOnUdp)
  cname_loop : CnameLoopSignalledRecommended q full
  last_name : RcodeOfLastName p.zones p.blocked q full

theorem responderFullOk_iff {p : Responder} {q full : Message} {on : Transport} :
    ResponderFullOk p q full on ↔ FullOkFields p q full on :=
  (fullOkFields_iff p q full on).symm

end DnsResponderSpec
