import StackProofs.Top.Glue.PollTcpStepCalls
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Join.HoldersSteps

/-! # One TCP step of egress names no row, and numbers one by the clock -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (RunsKept)
open TcpTop (Counted NumbersFrom)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

theorem TcpEgressCalls.numbered {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem)
    {first last : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {before after : Bool} (calls : TcpEgressCalls mem now first before last after) :
    RunsKept mem first last := by
  induction calls with
  | nil => exact .refl _
  | prepared _ run ih => exact ih.trans (.of_prepare laws run)
  | deferred _ run ih => exact ih.trans (.of_deferred laws run)
  | unsent _ run ih => exact ih.trans (.of_unsent laws run)
  | waiting _ run ih => exact ih.trans (.of_marked laws run)
  | emitted _ run ih => exact ih.trans (.of_emit laws run)

theorem TcpEgressCalls.chosen {mem : fictionet_layer_tcp.memory.Memory TM B G C O} (laws : TcpStorageLaws mem)
    {first last : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {before after : Bool}
    (calls : TcpEgressCalls mem now first before last after) (counted : Counted mem first) :
    NumbersFrom mem (Machines.callTime now) first last := by
  induction calls with
  | nil => exact .refl _
  | prepared _ run ih => exact ih.trans (.of_prepare laws (ih.counted counted) le_rfl run)
  | deferred _ run ih => exact ih.trans (.of_deferred laws (ih.counted counted) run)
  | unsent _ run ih => exact ih.trans (.of_unsent laws (ih.counted counted) run)
  | waiting _ run ih => exact ih.trans (.of_waiting laws run)
  | emitted _ run ih => exact ih.trans (.of_emit laws run)

theorem tcp_step_numbered {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {isIp : Bool} {s s' : ifaceOn! lm im} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    RunsKept tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host set'.tcp.host :=
  (tcp_step_calls isIp driver tcp udp step).1.choose_spec.numbered laws

end StackGlue.Poll
