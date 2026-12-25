import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedSchedule
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPullTrace

/-! # `Udp.pull` with no SEND error owed while cold wildcards wait

After a step that answered `.Retry` the scheduler may pull UDP: at once, when a
lower frame went out (`egressRound`), or before it resumes (`udpPulled`).
With no SEND error owed a native pull has no error to hand up. It looks at one
queued head, and either leaves every queue as it was and answers `Nothing`, or
drops that head and reports it, because it does not fit or its source is gone.

A wildcard that waits for an IPv6 lookup keeps its lookup, its index and its
occurrence through every such pull, unless it is itself the head that does not
fit. When every queued head may stay (`UdpHeadsStay`), every answer is `Nothing`
and the history is the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- A history whose wildcards are settled, as after a step that answered
`.Retry`, is literally the same after a pull with no report. -/
theorem ColdWildcardResolvingHistory.next_settled {history : ColdWildcardResolvingHistory}
    (settled : history.base.tracked.map (·.settled) = history.base.tracked)
    (noRefusal : history.base.refusal = none) :
    history.next .empty (history.base.tracked.map (·.settled)) none history.lookups [] = history := by
  obtain ⟨⟨events, tracked, refusal⟩, lookups, log⟩ := history
  dsimp only at settled noRefusal
  subst noRefusal
  simp [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next, settled]

/-- The state a scheduler round leaves. -/
def EgressAdvance.state {S : Type} : EgressAdvance S → S
  | .next state _ => state
  | .stop state _ _ => state

#print axioms ColdWildcardResolvingHistory.next_settled
end StackGlue.Poll
