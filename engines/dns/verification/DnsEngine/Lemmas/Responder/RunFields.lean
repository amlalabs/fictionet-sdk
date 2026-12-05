import Dns.Spec.Run
import FictionetEngineDns

/-! # The parts of `Dns.Run.ResponderFullOk` by name

`Dns.Run.ResponderFullOk` states its obligations as one conjunction. Here they
are a structure with one named field per obligation, in the spec's order, and
an iff with the spec's form (from `mk_iff`); the spec itself is unchanged. -/

namespace DnsResponderSpec

open Dns Dns.Run

/-- The obligations of `Dns.Run.ResponderFullOk p q full`, by name. -/
@[mk_iff fullOkFields_iff]
structure FullOkFields (p : Responder) (q full : Message) : Prop where
  cd : CdCopied q full
  recursion : ∃ pursued, RecursionResponseRules p.recursionAvailable pursued q full
  aa : AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full
  answers : AnswerRRSetsComplete p.held q full ∧ AxfrAnswerOk q full
  addresses : AdditionalAddresses p.held full
  notimp : p.supportedOpcode q.header.opcode = false → ¬ StandardQuestionOverflow q →
    NotImpResponse q full
  zones : q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
    (∀ o, q.opt? = some o → o.version.val = 0) →
    ¬ TransferRefusal q full → ¬ ServerFailure full →
    ∀ z ∈ p.zones, ServedZoneRules p.zones q full z
  cname_loop : CnameLoopSignalledRecommended q full

theorem responderFullOk_iff {p : Responder} {q full : Message} :
    ResponderFullOk p q full ↔ FullOkFields p q full :=
  (fullOkFields_iff p q full).symm

end DnsResponderSpec
