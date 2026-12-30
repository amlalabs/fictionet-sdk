import Http1Engine.Refusals

/-! # The server's diagnosis and status for each request fault -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_proto_http1.http1.head (RequestError)

namespace Http1Reports

theorem reply_agrees (err : RequestError) :
    rules.error_for err = ok (reply err).1 ∧ rules.error_status (reply err).1 = ok (reply err).2 := by
  cases err <;> try exact ⟨rfl, rfl⟩
  case Framing fault => cases fault <;> exact ⟨rfl, rfl⟩

end Http1Reports
