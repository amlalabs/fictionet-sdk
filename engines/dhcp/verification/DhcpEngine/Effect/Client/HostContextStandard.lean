import FictionetEngineDhcp.Groups.HostContext
import DhcpEngine.Effect.Result

/-! # `HostContext::STANDARD`, the one place proofs read it

Form: not yet the method's form: `standard_keepalive_ge` reads one field of the constant.

The standard host keeps TCP keepalives at RFC 1122's two hours. The only
proof that unfolds `HostContext.STANDARD`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The standard host's keepalive interval is at least two hours. -/
theorem standard_keepalive_ge : HostContext.STANDARD.keepalive_interval_seconds >= 7200#u32 := by
  unfold HostContext.STANDARD
  simp

end DhcpEffect
