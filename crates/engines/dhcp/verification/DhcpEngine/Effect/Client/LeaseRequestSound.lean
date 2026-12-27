import FictionetEngineDhcp.Groups.lease_request_sound
import DhcpEngine.Effect.Send.Defs

/-! # `lease_request_sound`, the one place proofs read it

Form: one outcome, the answer stated exactly by when it is `true`
(`lease_request_sound_spec`). It is the only proof that unfolds
`lease_request_sound`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- `lease_request_sound` rejects finite `Seconds 0xFFFFFFFF` (reserved for
infinity, RFC 2131 §3.3). -/
theorem lease_request_sound_spec (lease : Option fictionet_engine_dhcp.Duration) :
    ∃ b, lease_request_sound lease = ok b ∧
      (b = true ↔ ∀ n, lease = some (.Seconds n) → n ≠ 4294967295#u32) := by
  cases lease with
  | none => simp [lease_request_sound]
  | some d =>
    cases d with
    | Seconds n => simp [lease_request_sound, bne_iff_ne]
    | Infinity => simp [lease_request_sound]

end DhcpEngineSend
