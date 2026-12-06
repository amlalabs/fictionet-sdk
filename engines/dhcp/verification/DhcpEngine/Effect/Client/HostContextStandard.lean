import FictionetEngineDhcp.Groups.HostContext
import DhcpEngine.Effect.Result

/-! # `HostContext::STANDARD`, the one place proofs read it

Form: one equation per field of the constant (`standard_ethernet` ..
`standard_keepalive_interval`); `standard_keepalive_ge` is read from them.

The standard host: on Ethernet, with TCP keepalives every two hours (RFC
1122), router discovery and multicast. The equations are the only proofs
that unfold `HostContext.STANDARD`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem standard_ethernet : HostContext.STANDARD.ethernet = true := by
  unfold HostContext.STANDARD; rfl

theorem standard_tcp_keepalive : HostContext.STANDARD.tcp_keepalive = true := by
  unfold HostContext.STANDARD; rfl

theorem standard_router_discovery : HostContext.STANDARD.router_discovery = true := by
  unfold HostContext.STANDARD; rfl

theorem standard_multicast : HostContext.STANDARD.multicast = true := by
  unfold HostContext.STANDARD; rfl

theorem standard_keepalive_interval :
    HostContext.STANDARD.keepalive_interval_seconds = 7200#u32 := by
  unfold HostContext.STANDARD; rfl

/-- The standard host's keepalive interval is at least two hours. -/
theorem standard_keepalive_ge : HostContext.STANDARD.keepalive_interval_seconds >= 7200#u32 := by
  rw [standard_keepalive_interval]

end DhcpEffect
