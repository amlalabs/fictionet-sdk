import FictionetEngineDhcp.Groups.HostContext
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build
import FictionetEngineDhcp.Groups.HostContext_STANDARD

/-! # `HostContext::STANDARD`, the one place proofs read it

Form: one outcome, `standard_eq`: the constant is the host context with every
feature on and keepalives every two hours.

The standard host: on Ethernet, with TCP keepalives every two hours (RFC
1122), router discovery and multicast. `standard_eq` is the only proof that
unfolds `HostContext.STANDARD`; the field equations (`standard_ethernet` ..
`standard_keepalive_interval`) and `standard_keepalive_ge` are read from
it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The effect lemma of `HostContext::STANDARD`. -/
theorem standard_eq :
    HostContext.STANDARD =
      DhcpBuild.hostContext (ethernet := true) (tcp_keepalive := true)
        (router_discovery := true) (multicast := true) (keepalive_interval_seconds := 7200#u32) := by
  unfold HostContext.STANDARD; rfl

theorem standard_ethernet : HostContext.STANDARD.ethernet = true := by
  rw [standard_eq]; rfl

theorem standard_tcp_keepalive : HostContext.STANDARD.tcp_keepalive = true := by
  rw [standard_eq]; rfl

theorem standard_router_discovery : HostContext.STANDARD.router_discovery = true := by
  rw [standard_eq]; rfl

theorem standard_multicast : HostContext.STANDARD.multicast = true := by
  rw [standard_eq]; rfl

theorem standard_keepalive_interval :
    HostContext.STANDARD.keepalive_interval_seconds = 7200#u32 := by
  rw [standard_eq]; rfl

/-- The standard keepalive interval is at least two hours. -/
theorem standard_keepalive_ge : HostContext.STANDARD.keepalive_interval_seconds >= 7200#u32 := by
  rw [standard_keepalive_interval]

end DhcpEffect
