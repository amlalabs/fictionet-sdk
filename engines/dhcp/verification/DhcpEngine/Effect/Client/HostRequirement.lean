import FictionetEngineDhcp.Groups.host_requirement
import DhcpEngine.Effect.Result

/-! # `host_requirement`, the one place proofs read it

Form: not yet the method's form: `host_requirement_ok` states only that the call answers.

The value RFC 1122 asks a host to use for a code, if any; it always answers
(`host_requirement_ok`), the only proof that unfolds `host_requirement`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- `host_requirement` answers for every code. -/
theorem host_requirement_ok (h : HostContext) (code : U8) :
    ∃ o, host_requirement h code = ok o := by
  unfold host_requirement
  split <;> simp

end DhcpEffect
