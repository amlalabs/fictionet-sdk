import StackProofs.Top.Glue.PollPublicUdpCheckedBindReach
import StackProofs.Top.Glue.PollPublicJoinedHistoryCompose

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {Q A : Type}
local notation "SelectedApi" =>
  (@pollApiWithSelectedUdpBind R MB TM UM B G C O U P Rows Addr udp.fictionet_layer_udpmemoryMemoryInst Q A)

theorem PollLiveStateByRows.with_selected_udp_bind
    {api : Api Layers Q A} {live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {set : Socks} {ctrl : Control}
    (reached : PollLiveStateByRows tcp udp api live initial s set ctrl joined) :
    PollLiveStateByRows tcp udp (SelectedApi api) live initial s set ctrl joined :=
  ⟨reached.related, pollReach_with_selected_udp_bind reached.prior, reached.lastNowLeMax,
    reached.clockMicros, reached.linkDue, reached.quiet, reached.startLive⟩

/-- Existing recorded calls and their observations belong to the extended
API without any change to the recorded segment's native endpoints. -/
def JoinedHistorySegment.with_selected_udp_bind
    {deviceMtu : U32} {api : Api Layers Q A}
    {live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop} {initial : Layers}
    {before after : State} {addressing addressingAfter : iface.Addressing}
    {ctrl ctrlAfter : Control} {joined joinedAfter : Layers}
    (segment : JoinedHistorySegment driver tcp udp deviceMtu api live initial
      before addressing ctrl joined after addressingAfter ctrlAfter joinedAfter) :
    JoinedHistorySegment driver tcp udp deviceMtu (SelectedApi api) live initial
      before addressing ctrl joined after addressingAfter ctrlAfter joinedAfter where
  calls := segment.calls
  observed := segment.observed
  routes := segment.routes
  startLive := segment.startLive.with_selected_udp_bind
  endLive := segment.endLive.with_selected_udp_bind

/-- A native segment that does not use selected bind can replay from the
actual current state. Its local start keeps every readiness witness. -/
theorem PollLiveStateByRows.replay_from_current
    {api : Api Layers Q A} {live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop}
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {set : Socks} {ctrl : Control}
    (reached : PollLiveStateByRows tcp udp (SelectedApi api) live initial s set ctrl joined) :
    PollLiveStateByRows tcp udp api live joined s set ctrl joined :=
  ⟨reached.related, .start, reached.lastNowLeMax, reached.clockMicros,
    reached.linkDue, reached.quiet, reached.startLive⟩

/-- Append the actual native segment to a prior selected-bind reach while
preserving the exact final concrete and joined states. -/
theorem PollLiveStateByRows.append_after_selected_bind
    {api : Api Layers Q A} {live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop}
    {initial current finish : Layers} {s : iface.InterfaceOf R MB} {set : Socks} {ctrl : Control}
    (prior : PollReach tcp udp (SelectedApi api) initial current)
    (segment : PollLiveStateByRows tcp udp api live current s set ctrl finish) :
    PollLiveStateByRows tcp udp (SelectedApi api) live initial s set ctrl finish :=
  ⟨segment.related, prior.append (pollReach_with_selected_udp_bind segment.prior),
    segment.lastNowLeMax, segment.clockMicros, segment.linkDue, segment.quiet, segment.startLive⟩

#print axioms PollLiveStateByRows.with_selected_udp_bind
#print axioms JoinedHistorySegment.with_selected_udp_bind
#print axioms PollLiveStateByRows.replay_from_current
#print axioms PollLiveStateByRows.append_after_selected_bind

end StackGlue.Poll
