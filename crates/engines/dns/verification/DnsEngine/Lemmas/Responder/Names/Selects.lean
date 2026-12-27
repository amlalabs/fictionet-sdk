import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Responder.Resolve.Selects

/-! # `selects` against `rfc/dns`

`selects_rfc`: `responder::resolve::selects` is `QuestionSelectsType` (RFC
1035 3.2.3), for every QTYPE and TYPE. It reads the call through
`selects_eq` and its answer through `selectsB_iff`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderNames

/-- RFC 1035 3.2.3: the TYPEs a QTYPE selects. -/
theorem selects_rfc (qtype kind : Std.U16) :
    ∃ r, responder.resolve.selects qtype kind = ok r ∧
      (r = true ↔ Dns.QuestionSelectsType qtype.val kind.val) := by
  refine ⟨_, DnsEffect.Responder.Resolve.selects_eq qtype kind, ?_⟩
  rw [DnsEffect.Responder.Resolve.selectsB_iff]
  unfold Dns.QuestionSelectsType Dns.RRType.any Dns.RRType.mailb Dns.RRType.maila
    Dns.RRType.mb Dns.RRType.mg Dns.RRType.mr Dns.RRType.md Dns.RRType.mf
  constructor <;> intro h <;> omega

end DnsResponderNames
