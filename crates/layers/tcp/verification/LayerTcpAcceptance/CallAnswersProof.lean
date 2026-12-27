import LayerTcpAcceptance.NamedReadings
import LayerTcpAcceptance.OpenAnswers

/-! # Every call of the application is answered as RFC 9293 says -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpSegmentCheck

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- With the settlement and the calls that run, the API of `CallAnswers` is the one that runs. -/
theorem callsBy_runs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) :
    callsBy mem deviceMtu (Tcp.settle mem) (inPlaceCall mem) = tcpHostApiWithSettleOn mem deviceMtu := by
  rw [callsBy, settlesBy_runs]
  refine congrArg (fun call => { tcpHostApiWithSettleOn mem deviceMtu with call := call })
    (funext fun s => funext fun now => funext fun q => ?_)
  rcases q with q | at_ | ⟨⟩ <;> rfl

/-- Every call of a host in the relation is answered as `AnswerOk` says. -/
theorem SizedRel.answered {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (given : SizedRel mem laws c s l h) :
    ∀ now call octets answer read s', tcpAdmits c.deviceMtu.val (call, octets) →
      inPlaceCall mem s now (call, octets) = ok ((answer, read), s') →
      ∀ filled ring,
        (∀ slot, ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok row ∧
          filled slot = row.isSome) →
        mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring →
        ∀ cs, Reads c l cs → AnswerOk mem c l cs filled ring.val.length now (call, octets) answer := by
  intro now call octets answer read s' _ run filled ring present taken cs reads
  have named (who : fictionet_interface_streams.tcp.TcpName) (asked : calledName call = some who) :=
    And.intro (not_held_refused given.1 asked run) (held_answered given reads asked run)
  have opened (opens : opensCall call = true) :
      AnswerOk mem c l cs filled ring.val.length now (call, octets) answer := by
    obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
    exact open_answers base.toRel reads.tags present taken opens run
  cases call
  case OpenActive => exact opened rfl
  case OpenPassive => exact opened rfl
  all_goals exact named _ rfl

/-- `CallAnswers`, of TCP as it runs. -/
theorem tcp_call_answers : CallAnswers tcpTakes Tcp.settle inPlaceCall := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨SizedRel mem laws, sized_starts laws counts, fun c => ⟨?_, fun _ _ _ given => given.answered⟩⟩
  rw [callsBy_runs]
  exact sized_meets laws c

end TcpLayerAcceptance
