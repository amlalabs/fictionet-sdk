import FictionetEngineDhcp.Groups.fresh_identifiers
import DhcpEngine.Effect.Send.Defs

/-! # `fresh_identifiers`, the one place proofs read it

Form: one outcome, the answer stated exactly by when it is `true`
(`fresh_identifiers_spec`). It is the only proof that unfolds
`fresh_identifiers`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- `fresh_identifiers` accepts `Random` and `Sequential` and rejects `Reuse`
(RFC 2131 §4.1). -/
theorem fresh_identifiers_spec (policy : XidPolicy) :
    ∃ b, fresh_identifiers policy = ok b ∧
      (b = true ↔ policy = .Random ∨ policy = .Sequential) := by
  cases policy <;> simp [fresh_identifiers]

end DhcpEngineSend
