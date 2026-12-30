import FictionetEngineDns

/-! # `responder::write::AnyAnswer::on`, the one place proofs read it

`AnyAnswer::on` chooses how a QTYPE ANY query is answered for each transport:
`One none` (one RRset, the first held) over UDP, `All` (every RRset) over TCP. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- The effect lemma of `AnyAnswer::on`. -/
theorem anyAnswer_on_eq (on : responder.Transport) :
    responder.write.AnyAnswer.on on = ok (match on with | .Udp => .One none | .Tcp => .All) := by
  unfold responder.write.AnyAnswer.on
  cases on <;> rfl

end DnsEffect.Responder.Write
