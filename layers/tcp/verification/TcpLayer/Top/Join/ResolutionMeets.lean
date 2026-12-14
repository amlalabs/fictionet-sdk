import RfcFormTcpInPlace
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionArrival

/-! Lift the existing TCP RFC proof with the native facts about resolution
waiters. An ordinary call leaves the resolution portion of the RFC log
alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem tcp_prepare_keeps
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) h := by
  have tcp := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus
    (cookieKey := cookieKey) (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  obtain ⟨out, next, events, run, kept, _⟩ := tcp.prepare now related
  exact ⟨out, next, events, run, kept⟩

theorem tcp_meets_open_resolution_of_arrival
    (arrive : ∀ {s next : Tcp M Bf Rn Rw Ow} {log h waits now b answer},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h →
      WaitersAccounted (mem := mem) s waits →
      (tcpTakes mem).arrive s now b = ok (answer, next) → WaitersAccounted (mem := mem) next waits) :
    MeetsRfc (tcpTakes mem) {call := inPlaceCall mem, admits := fun _ => tcpAdmits deviceMtu}
      (openResolutionForm config deviceMtu key cookieKey) tcpReading TcpProtoSpec.maxIpPayload tcpBack
      (fun _ _ => True) (OpenResolutionRel mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have base := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus
    (cookieKey := cookieKey) (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  have clock (l : List (CallsEv Msg)) (now : U64) :
      (openResolutionForm config deviceMtu key cookieKey).clock l now =
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    resolution_clock l now
  have latest (l : List (CallsEv Msg)) :
      (openResolutionForm config deviceMtu key cookieKey).latest l =
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l :=
    resolution_latest l
  refine {
    kept := open_resolution_kept
    arrive := ?_
    call := ?_
    pull := ?_
    header := ?_
    want := ?_
    prepare := ?_
    unblocked := tcp_resolution_unblocked
    wake := ?_
    progress := ?_ }
  · intro s log h now b rel evidence
    obtain ⟨answer, next, result, hands, steps⟩ := base.arrive now b rel.1 evidence
    have done := TcpEffect.takes_arrive_answer_done mem result
    subst answer
    refine ⟨.Done, next, result, hands, ?_⟩
    rcases steps with delivered | untaken
    · obtain ⟨es, step⟩ := delivered
      have active := step.1 (by intro held; cases held)
      have nextRel := rel.of_ordinary active rfl (fun marks => arrive rel.1 marks result)
      refine Or.inl ⟨es, fun _ => nextRel, ?_, ?_, ?_, ?_⟩
      · rw [clock]; exact step.2.1
      · rw [clock]; exact nextRel.onTime step.2.2.1
      · intro held
        cases held
      · intro x up
        cases up
    · obtain ⟨_, owes, control, es, related, atTime, onTime⟩ := untaken
      have nextRel := rel.of_ordinary related rfl (fun marks => arrive rel.1 marks result)
      refine Or.inr ⟨rfl, owes, control, es, nextRel, ?_, ?_⟩
      · rw [clock]; exact atTime
      · rw [clock]; exact nextRel.onTime onTime
  · intro s log h now q admits rel
    obtain ⟨answer, next, es, result, kept, atTime, onTime⟩ := base.call now q admits rel.1
    have nextRel := rel.of_ordinary kept rfl (fun marks => in_place_call_waiters_accounted laws marks result)
    simp only [clock]
    exact ⟨answer, next, es, result, nextRel, atTime, nextRel.onTime onTime⟩
  · intro s log h now rel
    obtain ⟨p, next, es, run, kept, atTime, onTime, refused⟩ := tcp_resolution_pull now rel
    exact ⟨p, next, es, run, kept, atTime, onTime, fun x up why _ => refused x up why⟩
  · intro s log h rq _
    cases rq
  · intro s log h now rq _
    cases rq
  · intro s log h now rel
    obtain ⟨o, prepared, es, read, kept, atTime, send, quiet⟩ := base.prepare now rel.1
    have preparedRel := rel.of_ordinary (es := es) (crossed := [])
      (by simpa only [List.append_nil] using kept) rfl
      (fun marks => marks.of_prepare (laws := laws) read)
    simp only [List.append_nil] at preparedRel
    simp only [clock]
    refine ⟨o, prepared, es, read, preparedRel, atTime, ?_, ?_⟩
    · intro hd selected
      subst o
      obtain ⟨bound, sized, onTime, emit, unsent, deferred⟩ := send hd rfl
      refine ⟨bound, sized, preparedRel.onTime onTime, ?_, ?_, ?_⟩
      · intro out len
        obtain ⟨next, out', es', run, sameLen, kept', atTime', onTime'⟩ := emit out len
        have nextRel := preparedRel.of_ordinary kept' rfl
          (fun marks => marks.of_emit rel.1.toRel read kept.toRel len run)
        exact ⟨next, out', es', run, sameLen, nextRel, atTime', nextRel.onTime onTime'⟩
      · intro why
        obtain ⟨next, es', run, kept', atTime', onTime'⟩ := unsent why
        have nextRel := preparedRel.of_ordinary kept' rfl
          (fun marks => marks.of_unsent rel.1.toRel read run)
        exact ⟨next, es', run, nextRel, atTime', nextRel.onTime onTime'⟩
      · obtain ⟨next, es', run, ⟨kept', defers⟩, atTime', onTime'⟩ := deferred
        have nextRel := preparedRel.of_ordinary kept' rfl
          (fun marks => marks.of_deferred rel.1.toRel read run)
        exact ⟨next, es', run, ⟨nextRel, by rw [clock]; exact defers⟩, atTime', nextRel.onTime onTime'⟩
    · intro none
      obtain ⟨onTime, wake⟩ := quiet none
      refine ⟨preparedRel.onTime onTime, fun done => ?_⟩
      obtain ⟨due, finish⟩ := wake done
      refine ⟨due, fun w read last recovered => ?_⟩
      obtain ⟨suffix, own, time, finished, _⟩ := recovered
      rw [latest] at time
      obtain ⟨_, waits, trace, _, _⟩ := preparedRel
      exact ⟨finish w read last ⟨suffix, own, time, finished⟩, waits, trace⟩
  · intro s log h rel
    obtain ⟨w, run, deadline⟩ := base.wake rel.1
    obtain ⟨_, waits, trace, _, _⟩ := rel
    refine ⟨w, run, ?_⟩
    rintro ⟨suffix, own, time, finish, _⟩ t missed
    rw [latest] at time
    exact deadline ⟨suffix, own, time, finish⟩ t
      (fun recoverable => missed (recoverable_with_resolution trace recoverable))
  · obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ := base.progress
    exact ⟨rank, burst,
      fun now s rel => taken now s rel.1,
      fun now s rel => empty now s rel.1,
      fun now s rel => prepare now s rel.1,
      (by intro s l h now s' s'' w rel; simp only [clock]; exact poll now s' s'' w rel.1),
      fun now hd s out next out' rel => emit now hd s out next out' rel.1,
      fun now hd s why next rel => unsent now hd s why next rel.1⟩

theorem tcp_meets_open_resolution :
    MeetsRfc (tcpTakes mem) {call := inPlaceCall mem, admits := fun _ => tcpAdmits deviceMtu}
      (openResolutionForm config deviceMtu key cookieKey) tcpReading TcpProtoSpec.maxIpPayload tcpBack
      (fun _ _ => True) (OpenResolutionRel mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) :=
  tcp_meets_open_resolution_of_arrival (laws := laws) fun _ accounted run =>
    accounted.of_arrive (laws := laws) run

#print axioms tcp_meets_open_resolution

end TcpLayerTopJoin
