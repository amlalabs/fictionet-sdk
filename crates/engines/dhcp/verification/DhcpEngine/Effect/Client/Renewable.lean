import FictionetEngineDhcp.Groups.Client_renewable
import DhcpEngine.Effect.Result

/-! # `Client::renewable`, the one place proofs read it

Form: iff (`renewable_effect`).

A client may renew early only when BOUND with a lease. `renewable_effect`
is the only proof that unfolds `Client.renewable`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The effect lemma of `Client::renewable`: it answers `true` exactly for
a BOUND client with a lease. -/
theorem renewable_effect (c : Client B M V D W S OFFERS OUT) (b : Bool) :
    Client.renewable asRef cl inst c = ok b ↔
      (b = true ↔ c.phase = Phase.Bound ∧ c.lease.isSome = true) := by
  unfold Client.renewable
  cases hp : c.phase <;> cases hl : c.lease <;> cases b <;> simp

end DhcpEffect
