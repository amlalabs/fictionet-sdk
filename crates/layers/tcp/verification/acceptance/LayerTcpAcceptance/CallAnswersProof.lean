import LayerTcpAcceptance.NamedReadings
import LayerTcpAcceptance.OpenAnswers
import LayerTcpAcceptance.ReleaseMutants

/-! # Every call of the application is answered as RFC 9293 says -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpSegmentCheck

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- With the settlement and the calls that run, the API of `CallAnswers` is the one that runs. -/
theorem callsBy_runs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)) (deviceMtu : U32) :
    callsBy mem memoryOf deviceMtu Tcp.settle Tcp.refit (inPlaceCall mem) = tcpHostApiWithSettleOn mem memoryOf deviceMtu := by
  rw [callsBy, settlesBy_runs]
  refine congrArg (fun call => { tcpHostApiWithSettleOn mem memoryOf deviceMtu with call := call })
    (funext fun s => funext fun now => funext fun q => ?_)
  rcases q with q | ⟨at_, sizes⟩ | ⟨⟩ <;> rfl

/-- Every call of a host in the relation is answered as `AnswerOk` says. -/
theorem GivesOf.answered {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (given : GivesOf mem laws c s l h) :
    ∀ now call octets answer read s', tcpAdmits c.deviceMtu.val (call, octets) →
      inPlaceCall mem s now (call, octets) = ok ((answer, read), s') →
      ∀ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring →
        ∀ cs, Reads mem c l cs → AnswerOk mem c l cs ring.val.length now (call, octets) answer := by
  intro now call octets answer read s' _ run ring taken cs reads
  have named (who : fictionet_interface_streams.tcp.TcpName) (asked : calledName call = some who) :=
    And.intro (not_held_refused given asked run) (held_answered given reads asked run)
  have opened (opens : opensCall call = true) :
      AnswerOk mem c l cs ring.val.length now (call, octets) answer := by
    have memory := given.memory
    obtain ⟨⟨-, _, base, -⟩, -⟩ := given
    exact open_answers base.toRel reads.tags memory taken opens run
  cases call
  case OpenActive => exact opened rfl
  case OpenPassive => exact opened rfl
  all_goals exact named _ rfl

/-- `CallAnswers`, of TCP as it runs. -/
theorem tcp_call_answers : CallAnswers tcpTakes Tcp.settle Tcp.refit inPlaceCall := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨GivesOf mem laws, gives_starts counts, fun memoryOf c => ⟨?_, fun _ _ _ given => given.answered⟩⟩
  rw [callsBy_runs]
  exact tcp_meets_settle_form

end TcpLayerAcceptance
