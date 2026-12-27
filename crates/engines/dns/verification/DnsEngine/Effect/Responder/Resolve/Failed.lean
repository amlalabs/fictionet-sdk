import FictionetEngineDns

/-! # `responder::resolve::failed`, the one place proofs read it

The reply when the lookup runs out of room: SERVFAIL with the question alone
(RFC 1035 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The reply `failed` answers: SERVFAIL, no AA, no records, not blocked,
the stage cut back to the question's name; every other part kept. -/
def failedOf (reply : responder.write.Reply) : responder.write.Reply :=
  { reply with
    rcode := responder.write.SERVFAIL, aa := false, answers := 0#usize, authorities := 0#usize,
    glue := 0#usize, extra := 0#usize, blocked := false, staged := reply.qname_len }

/-- The effect lemma of `failed`. -/
theorem failed_eq (reply : responder.write.Reply) :
    responder.resolve.failed reply = ok (failedOf reply) := by
  unfold responder.resolve.failed failedOf; rfl

end DnsEffect.Responder.Resolve
