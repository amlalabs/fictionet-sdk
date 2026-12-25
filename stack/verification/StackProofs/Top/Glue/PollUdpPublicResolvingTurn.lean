import StackProofs.Top.Glue.PollUdpPublicPollTcpTurn
import StackProofs.Top.Glue.PollAdmittedClockNativeConcrete
import StackProofs.Top.Glue.PollUdpPublicEgressRetryLower
import StackProofs.Top.Glue.PollUdpPublicEgressSentMedia
import StackProofs.Top.Glue.PollUdpPublicEgressSentSockets
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryStep
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingNotice

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open UdpLayerSim UdpLayerTop UdpLayerRfc StackEffect.StorageSliceVec
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
variable {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}

local notation "Live" =>
  PublicPollEgressAt pack laws ipCfg e4 g4 g6 six ctor (history.Reaches udp c₀ facts n) ll il ih
local notation "Ready" =>
  IndexedPublicTransportReady (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6)
    (six := six) (ctor := ctor) pack ll il ih
local notation "AtTurn" => (fun (s : State) lh => Live s lh ∧ Ready (iface.InterfaceOf.stack (EgressState.ifaceState s)) lh)

theorem ColdWildcardResolvingHistory.reaches_of_udp_eq
    {before after : Sockets} (eq : after.udp = before.udp)
    (live : history.Reaches udp c₀ facts n before) :
    history.Reaches udp c₀ facts n after := by
  obtain ⟨reached, es, lookups, at_, events, log⟩ := live
  refine ⟨reached, es, lookups, ?_, events, log⟩
  unfold ColdWildcardResolvingHistory.At at *
  rw [eq]
  exact at_

/-- Every actual TCP branch advances the physical network and keeps the
resolving UDP state at the returned socket set. -/
private theorem resolving_turn_tcp
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (went, s', dev', set'))
    (live : AtTurn start lh)
    (station : isIp = false → start.ifaceState.stack.link.medium = .Ethernet ∧
      LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh := by
  have keeps {before after : Sockets} (eq : after.udp = before.udp) :=
    ColdWildcardResolvingHistory.reaches_of_udp_eq (udp := udp) (c₀ := c₀) (facts := facts)
      (n := n) (history := history) eq
  cases went with
  | Nothing => exact PublicPollEgressAt.tcp_step_nothing_at_turn keeps run live
  | Full => exact PublicPollEgressAt.tcp_step_full_preserves_history keeps run live
  | Retry => exact PublicPollEgressAt.tcp_step_retry_aligned keeps run live
  | Sent =>
    cases isIp with
    | false => exact PublicPollEgressAt.tcp_step_ethernet_sent keeps run live (station rfl).1 (station rfl).2
    | true => exact PublicPollEgressAt.tcp_step_ip_sent keeps run live

theorem public_resolving_turn_tcp
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (went, s', dev', set'))
    (live : AtTurn start lh)
    (medium : isIp = false → start.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent start.ifaceState.stack.link) :
    EgressLinkDeviceReached driver now AtTurn start ⟨s', dev', set'⟩ lh :=
  resolving_turn_tcp run live (fun ethernet => ⟨medium ethernet, coherent⟩)

#print axioms public_resolving_turn_tcp
end StackGlue.Poll
