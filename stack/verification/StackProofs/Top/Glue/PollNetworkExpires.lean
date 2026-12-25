import StackProofs.Top.Glue.PollEgressSocketReplay
import StackProofs.Top.Glue.PollTcpActiveNetworkLeaves

/-! # The network history through the end of the overdue reassemblies -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A linked Link/IP history and a ready stack go on through the end of the overdue reassemblies. -/
theorem networkExpires_of_ready {E₁ E₂ : Type}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop} {stackReady : Stack R MB → Prop}
    (step : IpExpireStep Rel₂) (ready : StackReadyExpires stackReady) :
    NetworkExpires (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady) := by
  intro point ip live ended
  obtain ⟨clock, after⟩ := ready live.2.2 ended
  have same := live.1.1.ip_eq
  change point.joined.lower.upper = _ at same
  exact ⟨clock, live.2.1.expire step (same ▸ clock) (same ▸ ended), after⟩

#print axioms networkExpires_of_ready

end StackGlue.Poll
