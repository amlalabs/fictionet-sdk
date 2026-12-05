import FictionetEngineDhcp.Groups.client_default
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.HostRequirement

/-! # `client_default`, the one place proofs read it

Form: not yet the method's form: `client_default_ok` states only that the call answers.

The value a client uses for a code no server and no default gave; it always
answers (`client_default_ok`), the only proof that unfolds `client_default`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- `client_default` answers for every code. -/
theorem client_default_ok (h : HostContext) (code : U8) : ∃ o, client_default h code = ok o := by
  obtain ⟨o, ho⟩ := host_requirement_ok h code
  unfold client_default
  split <;> (try split) <;> (try split) <;> simp [ho]

end DhcpEffect
