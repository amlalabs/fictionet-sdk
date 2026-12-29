import LayerTcpAcceptance.LessonTold
import LayerTcpAcceptance.PlaceClose
import LayerTcpAcceptance.PlaceRead
import LayerTcpAcceptance.PlaceWrite

/-! # The calls by place are calls on the name the place holds

`PlaceCallsOk` (`StackCalls`), of the functions that run and on `LessonRel`: each call leaves the lesson the
host holds as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A call that leaves the lesson, on `LessonRel`. -/
theorem LessonRel.made (given : LessonRel mem laws c s l h) {now : U64} {q : HostQ} {a : HostA}
    (same : s'.too_big = s.too_big) (made : Made mem c (SizedRel mem laws c) l h now q a s') :
    Made mem c (LessonRel mem laws c) l h now q a s' :=
  let ⟨es, kept, at_, onTime⟩ := made
  ⟨es, ⟨kept, (given.2.of_same same).append es _⟩, at_, onTime⟩

theorem place_calls_ok (given : LessonRel mem laws c s l h) (right : Answered mem (inPlaceCall mem) c s l) :
    PlaceCallsOk mem (stackFns mem) (tcpTakes mem) c (LessonRel mem laws c) s l h := by
  refine ⟨fun now place => ?_, fun now place => ?_, fun now place data => ?_, fun now place out => ?_⟩
  · obtain ⟨o, next, who, run, same, isName, made, answers⟩ := given.1.closeAt right now place
    refine ⟨o, next, who, run, isName, ?_⟩
    rcases o with _ | _ | _ <;> exact ⟨given.made same made, answers⟩
  · obtain ⟨o, next, who, run, same, isName, made, answers⟩ := given.1.abortAt right now place
    exact ⟨o, next, who, run, isName, given.made same made, answers⟩
  · obtain ⟨o, next, run, same, free, held⟩ := given.1.writeAt now place data
    refine ⟨o, next, run, fun no => ⟨⟨(free no).1, given.2.of_same same⟩, (free no).2⟩, fun who at_ is => ?_⟩
    obtain ⟨made, answers⟩ := held who at_ is
    refine ⟨?_, answers⟩
    cases o with
    | Ok n =>
      obtain ⟨⟨part, octets, made⟩, later⟩ := made
      exact ⟨⟨part, octets, given.made same made⟩, later⟩
    | Err why => exact given.made same made
  · obtain ⟨o, next, out', run, same, size, free, held⟩ := given.1.readAt right now place out
    refine ⟨o, next, out', run, size, fun no => ⟨⟨(free no).1, given.2.of_same same⟩, (free no).2⟩,
      fun who at_ is => ?_⟩
    have told := held who at_ is
    rcases o with ⟨n, owes⟩ | why
    · exact ⟨given.made same told.1, told.2⟩
    · exact ⟨given.made same told.1, told.2⟩

end TcpLayerAcceptance
