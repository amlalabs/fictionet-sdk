import LayerTcpAcceptance.BelowProof
import LayerTcpAcceptance.CallAnswersProof
import LayerTcpAcceptance.InUseHold
import LayerTcpAcceptance.NamesLeftHold
import LayerTcpAcceptance.NamesProof
import LayerTcpAcceptance.PlaceCallsProof
import LayerTcpAcceptance.PlacesProof

/-! # What the stack asks of TCP holds: `StackCalls` -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- `StackCalls`, of TCP as it runs. -/
theorem tcp_stack_calls : StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall stackFns := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨LessonRel mem laws, lesson_starts laws counts, fun memoryOf c => ⟨?_, fun s l h given => ?_⟩⟩
  · rw [callsBy_runs]
    exact lesson_meets laws c
  have gives := given.1
  have right : Answered mem (inPlaceCall mem) c s l := gives.answered
  exact ⟨right,
    ⟨gives.names, gives.places, gives.inUse, gives.namesLeft, gives.idleWake, gives.waitsBelow,
      fun _ _ _ _ prepared early deferred => gives.deferredWaits prepared early deferred⟩,
    place_calls_ok given right, below_ok given⟩

end TcpLayerAcceptance
