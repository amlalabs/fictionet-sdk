import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLater
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative

/-! # A native `udp_step` that answered `.Retry`, on the history of every public SEND -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- A lookup is named only for an IPv6 SEND. -/
theorem TransportRetryCrossed.token_v6 {isIp : Bool} {s s' : Stack R MB}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {answer : TransportRetryAnswer}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpLayerTop.IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq answer linkCrossed ipCrossed) (hop : U128)
    (named : answer = .later (some hop)) : ∃ address, rq.destination = .V6 address := by
  subst named
  obtain ⟨_, _, _, hd, _, _, _, header, next, _⟩ := crossed.token_names_next_hop
  cases family : rq.destination with
  | V6 address => exact ⟨address, rfl⟩
  | V4 _ =>
    obtain ⟨_, v4⟩ := ip_ready_v4_next_hop family header
    rw [next] at v4; cases v4

end StackGlue.Poll
