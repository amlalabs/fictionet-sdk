import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls

/-! # The standing reservations through each step of a poll

One theorem for each native step that writes the sockets, named as its field in
`PublicPollStepLaws`. The other fields write no socket: `clock`, `routes`, `acquiring`,
`lowerStep`, `drainReady` and `maintenance`. None asks anything of the model or of what
the step did: no step of a poll gives, ends or changes a reservation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {R MB : Usize}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpRoomsMade.slowSync {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {s : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp s before = ok next) : UdpRoomsMade udp next.udp :=
  rooms.aged entriesLaw (udpSyncSlow_aged storage entriesLaw ran)

theorem UdpRoomsMade.bootstrapRead {before next : Socks} (rooms : UdpRoomsMade udp before.udp) {active : Bool}
    (ran : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, next)) :
    UdpRoomsMade udp next.udp := by rw [udpBootstrapRead_same ran]; exact rooms

theorem UdpRoomsMade.frame {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {s stack : Stack R MB} {frame : Slice U8}
    (ran : Stack.deliver_frame (socketUpper tcp udp) s before frame = ok (stack, next)) : UdpRoomsMade udp next.udp :=
  rooms.aged entriesLaw (udpDeliverFrame_aged storage entriesLaw ran)

theorem UdpRoomsMade.pullPhase {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {s s' : iface.InterfaceOf R MB} {quiet : Bool}
    (ran : iface.InterfaceOf.pull_phase tcp udp s before = ok (quiet, s', next)) : UdpRoomsMade udp next.udp :=
  rooms.aged entriesLaw (udpPullPhase_aged storage entriesLaw ran)

theorem UdpRoomsMade.tcpStep {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    {s s' : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D} {went : iface.Went} {isIp : Bool}
    (ran : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev before = ok (went, s', dev', next)) :
    UdpRoomsMade udp next.udp := by rw [tcpStep_udp_same ran]; exact rooms

theorem UdpRoomsMade.udpStep {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D} {went : iface.Went} {isIp : Bool}
    (ran : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev before = ok (went, s', dev', next)) :
    UdpRoomsMade udp next.udp := rooms.aged entriesLaw (udpStep_aged storage ran)

theorem UdpRoomsMade.udpPull {before next : sockets.udp.UdpSockets UM UE U P Rows Addr} (rooms : UdpRoomsMade udp before)
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {tick : U64}
    {handed : Bool} (ran : sockets.udp.UdpSockets.pull_all udp before tick = ok (handed, next)) : UdpRoomsMade udp next :=
  rooms.aged entriesLaw (udpPullAll_aged storage entriesLaw ran)

theorem UdpRoomsMade.sweep {before next : Socks} (rooms : UdpRoomsMade udp before.udp) {swept : Bool}
    (ran : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, next)) :
    UdpRoomsMade udp next.udp := by rw [udpFinishEgress_same ran]; exact rooms

theorem UdpRoomsMade.finishPoll {before next : Socks} (rooms : UdpRoomsMade udp before.udp) {tick : U64} {swept : Bool}
    (ran : sockets.upper.SocketSet.finish_poll tcp udp before tick = ok (swept, next)) :
    UdpRoomsMade udp next.udp := by
  unfold sockets.upper.SocketSet.finish_poll at ran
  have same_ := udpFinishEgress_same ran
  rw [same_]
  exact rooms

#print axioms UdpRoomsMade.slowSync
#print axioms UdpRoomsMade.bootstrapRead
#print axioms UdpRoomsMade.frame
#print axioms UdpRoomsMade.pullPhase
#print axioms UdpRoomsMade.tcpStep
#print axioms UdpRoomsMade.udpStep
#print axioms UdpRoomsMade.udpPull
#print axioms UdpRoomsMade.sweep
#print axioms UdpRoomsMade.finishPoll

end StackGlue.Poll
