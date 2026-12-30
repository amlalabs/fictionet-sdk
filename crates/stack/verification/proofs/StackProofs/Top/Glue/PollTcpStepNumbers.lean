import StackProofs.Top.Glue.PollTcpStepCalls
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Join.HoldersSteps

/-! # The calls that TCP's egress makes of the TCP layer name no row, and number one by the clock -/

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
    {first last : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {before after : Bool}
    (calls : TcpEgressCalls mem now first before last after) :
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

end StackGlue.Poll
