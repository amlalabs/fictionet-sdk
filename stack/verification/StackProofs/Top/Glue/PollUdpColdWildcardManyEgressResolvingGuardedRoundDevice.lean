import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundTurns
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundRun
import StackProofs.Top.Glue.PollLinkDeviceFramesEgressTurns

/-! # The Link history and device writes across a round while cold wildcards wait

`ready` can be `EgressLinkDeviceReached` from one fixed state. Then each state
of a round keeps the Link history that state had, the events since, and the
device writes that match them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}

theorem EgressTransportLinkDeviceLaws.resolvingGuarded
    (laws : EgressTransportLinkDeviceLaws driver now tcp udp isIp live) (origin : State) (links : List PollLinkEv) :
    ColdWildcardResolvingGuardedTransportLaws driver now tcp udp isIp c₀ facts₀ n
      fun s => EgressLinkDeviceReached driver now live origin s links := by
  exact {
    tcpStep := fun step reached => reached.then fun _ => laws.tcpStep step
    udpStep := fun step reached _ => reached.then fun _ => laws.udpStep step
    tcpWake := fun read nonzero reached => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.tcpWake read nonzero live)
    tcpDone := fun done reached => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.tcpDone done live) }

theorem EgressNativeLinkDeviceLaws.resolvingGuarded
    (laws : EgressNativeLinkDeviceLaws driver now tcp udp isIp live)
    (transport : EgressTransportLinkDeviceLaws driver now tcp udp isIp live)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) (origin : State) (links : List PollLinkEv) :
    ColdWildcardResolvingGuardedNativeLaws driver now tcp udp isIp c₀ facts₀ n
      fun s => EgressLinkDeviceReached driver now live origin s links := by
  exact {
    clock := fun read reached => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.clock read live)
    lowerStep := fun step reached => reached.then fun _ => laws.lower step
    expire := fun ended reached => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.expire ended live)
    turn := fun run reached at_ => (transport.resolvingGuarded origin links).turn storage sendFacts run reached at_
    pull := fun clock run reached _ => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.pull clock run live)
    textWaits := fun called reached => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.textWaits called live)
    finish := fun run reached => reached.then fun _ live =>
      EgressLinkDeviceReached.withoutFrames rfl (laws.sweep run live) }

#print axioms EgressTransportLinkDeviceLaws.resolvingGuarded
#print axioms EgressNativeLinkDeviceLaws.resolvingGuarded

end StackGlue.Poll
