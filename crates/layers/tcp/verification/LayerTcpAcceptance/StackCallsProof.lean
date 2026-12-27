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
theorem tcp_stack_calls : StackCalls tcpTakes Tcp.settle inPlaceCall stackFns := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨LessonRel mem laws, lesson_starts laws counts, fun c => ⟨?_, fun s l h given => ?_⟩⟩
  · rw [callsBy_runs]
    exact lesson_meets laws c
  have sized := given.1
  have right : Answered mem (inPlaceCall mem) c s l := sized.answered
  exact ⟨right,
    ⟨sized.names, sized.places, sized.inUse, sized.namesLeft, sized.idleWake, sized.waitsBelow,
      fun _ _ _ _ prepared early deferred => sized.deferredWaits prepared early deferred⟩,
    place_calls_ok given right, below_ok given⟩

end TcpLayerAcceptance
