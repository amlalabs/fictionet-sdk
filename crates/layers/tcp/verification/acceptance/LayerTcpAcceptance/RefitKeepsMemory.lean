import LayerTcpAcceptance.CallAnswersWrong
import LayerTcpAcceptance.SettleAnswersHold
import TcpLayer.Lemmas.Settle.RefitKeeps
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Answers.Open
import TcpLayer.Top.Join.PlacesAfter

/-! # A `Tcp::refit` that takes no memory

`keepsMemory` settles the place and answers `true`, and leaves the old memory in it. `CallAnswers` refuses it
(`kept_memory_refused`): after a `true` for memory without an octet, the next OPEN of the place must be refused for want
of resources, and this host opens it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpTop TcpLayerAnswers TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpHostAnswer)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- The place settles and keeps the memory it had; what came with the call is dropped. -/
def keepsMemory : Refit := fun mem s at_ _ => Tcp.settle mem s at_

/-- A TCP host on `heapMem`. -/
abbrev HeapHost := Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed)

section

variable {s s' s'' : HeapHost}
  {row : HeapRow} {l : List (CallsEv Msg)} {h : List LayerEv} {octets : Slice U8} {answer : TcpHostAnswer}
  {read : List U8}

end

/-- Memory without an octet. -/
abbrev noMemory : RowPlaces := ⟨0#usize, 0#usize, 0#usize, 0#usize⟩

end TcpLayerAcceptance
