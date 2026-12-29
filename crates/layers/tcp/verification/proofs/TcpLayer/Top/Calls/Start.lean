import TcpLayer.Top.Calls.Relation

/-! # A host that did nothing owes nothing -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The empty log is finished as it stands: no event of the host is owed. -/
theorem finished_start : (tcpForm config key cookieKey deviceMtu).Finished [] := by
  refine ⟨⟨?_, ⟨_, ResolutionTrace.empty⟩, fun _ _ _ named => nomatch named⟩, trivial⟩
  exact HostCalls.form_finished_nil (cookies := tcpCookieTags cookieKey)

/-- The rules ask nothing by time 0 of a host that did nothing. -/
theorem recoverable_start : (tcpForm config key cookieKey deviceMtu).Recoverable [] 0 :=
  ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), finished_start⟩

end TcpTop

#print axioms TcpTop.recoverable_start
