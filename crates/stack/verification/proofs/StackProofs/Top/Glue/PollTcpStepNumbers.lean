import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollTcpStepCalls
import TcpLayer.Top.Join.HoldersSteps

/-! # One TCP step of egress numbers no row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (RunsKept)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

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

theorem tcp_step_numbered {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {isIp : Bool} {s s' : ifaceOn! lm R MB} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    RunsKept tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host set'.tcp.host :=
  (tcp_step_calls isIp driver tcp udp step).1.choose_spec.numbered laws

end StackGlue.Poll
