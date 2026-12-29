import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls

/-! # The standing reservations through each step of a poll

One theorem for each native step that writes the sockets, named as its field in
`PublicPollStepLaws`. The other fields write no socket: `clock`, `routes`, `acquiring`,
`lowerStep`, `drainReady` and `maintenance`. None asks anything of the model or of what
the step did: no step of a poll gives, ends or changes a reservation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {D TM UM TE UE B G C O U P Rows Addr : Type} {im : IpMemory}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpRoomsMade.tcpStep {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    {s s' : ifaceOn! lm im} {now : time.Instant} {dev dev' : D} {went : iface.Went} {isIp : Bool}
    (ran : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev before = ok (went, s', dev', next)) :
    UdpRoomsMade udp next.udp := by rw [tcpStep_udp_same ran]; exact rooms

theorem UdpRoomsMade.udpStep {before next : Socks} (rooms : UdpRoomsMade udp before.udp)
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : ifaceOn! lm im} {now : time.Instant} {dev dev' : D} {went : iface.Went} {isIp : Bool}
    (ran : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev before = ok (went, s', dev', next)) :
    UdpRoomsMade udp next.udp := rooms.aged entriesLaw (udpStep_aged storage ran)

#print axioms UdpRoomsMade.tcpStep
#print axioms UdpRoomsMade.udpStep
end StackGlue.Poll
