import StackProofs.Top.Glue.PollUdpPublicPollDeviceHistory
import StackProofs.Top.Glue.PollLinkDeviceFramesEgressTurns
import StackProofs.Top.Glue.PollTcpEgressSpecCore

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {driver : device.Device D} {now : time.Instant} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
variable {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv}

local notation "Live" =>
  IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
local notation "Fresh" => (fun (s : State) lh => Live s lh ∧
  IpLast6FreshAtPollClock (iface.InterfaceOf.stack (EgressState.ifaceState s)))

/-- An exact stack and UDP return carries the indexed histories through a TCP writeback. -/
theorem IndexedPublicPollEgressAt.of_stack_udp_eq
    {before after : State} {lh : List PollLinkEv}
    (live : Live before lh)
    (stack : after.ifaceState.stack = before.ifaceState.stack)
    (udpState : after.sockets.udp = before.sockets.udp) : Live after lh := by
  refine ⟨by simpa only [stack] using live.lower, stack.symm ▸ live.ready,
    stack.symm ▸ live.sources, ?_⟩
  obtain ⟨current, added, atStart, exactHistory⟩ := live.udpHistory
  refine ⟨current, added, ?_, exactHistory⟩
  unfold ColdWildcardEgressHistory.At at *
  rw [udpState]
  exact atStart

/-- Native idle TCP prepare updates the literal TCP host with no writes to the
driver. The same reached stack, route clock, and indexed UDP history remain. -/
theorem IndexedPublicPollEgressAt.tcp_step_nothing
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev
      start.sockets = ok (.Nothing, s', dev', set')) (atStart : Fresh start lh) :
    EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh := by
  obtain ⟨rfl, rfl, _, _, rfl⟩ := tcp_step_nothing_inv run
  exact EgressLinkDeviceReached.withoutFrames rfl ⟨atStart.1.of_stack_udp_eq rfl rfl, atStart.2⟩

/-- With fresh native step receipts, the actual TCP wake/completion writebacks
close the indexed Link/device transport-turn fold. -/
theorem IndexedPublicPollEgressAt.transport_turn_of_steps
    (tcpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → went ≠ .Nothing → Fresh start lh →
      EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh)
    (udpStep : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
      {set' : Sockets} {went : iface.Went} {lh : List PollLinkEv},
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (went, s', dev', set') → Fresh start lh →
      EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh)
    {start : State} {s' : iface.InterfaceOf R MB} {dev' : D} {set' : Sockets}
    {tcpDue udpMay changed marked : Bool} {went : iface.Went} {lh : List PollLinkEv}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked))
    (atStart : Fresh start lh) :
    EgressLinkDeviceReached driver now Fresh start ⟨s', dev', set'⟩ lh := by
  have turns : EgressTransportLinkDeviceLaws driver now tcp udp isIp Fresh :=
    { tcpStep := fun {start s' dev' set' went lh} step live => by
        by_cases idle : went = .Nothing
        · subst went
          exact IndexedPublicPollEgressAt.tcp_step_nothing step live
        · exact tcpStep step idle live
      udpStep := udpStep
      tcpWake := fun _ _ live => ⟨live.1.of_stack_udp_eq rfl rfl, live.2⟩
      tcpDone := fun _ live => ⟨live.1.of_stack_udp_eq rfl rfl, live.2⟩ }
  exact turns.turn run atStart

#print axioms IndexedPublicPollEgressAt.of_stack_udp_eq
#print axioms IndexedPublicPollEgressAt.tcp_step_nothing
#print axioms IndexedPublicPollEgressAt.transport_turn_of_steps

end StackGlue.Poll
