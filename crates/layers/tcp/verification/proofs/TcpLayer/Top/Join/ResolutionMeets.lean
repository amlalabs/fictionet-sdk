import RfcFormTcpInPlace
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.TakesRefused
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Top.Join.WaitersHeldCalls
import TcpLayer.Top.Join.WaitersHeldSent

/-! Lift the TCP RFC proof over the strict form with the native facts about resolution
waiters. An ordinary call leaves the resolution portion of the RFC log
alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- `prepare` keeps the invariant, and what it logs its timers made: no deferral is among it. -/
theorem tcp_prepare_made
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) h ∧
      MadeAt r (r.clock log now) events := by
  obtain ⟨out, next, events, run, kept, made, _⟩ :=
    TcpLayerTopAssemblyDischarges.phaseFourTimersPlus.prepare_step now related
  exact ⟨out, next, events, run, kept, made⟩

theorem tcp_prepare_keeps
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) h := by
  obtain ⟨out, next, events, run, kept, _⟩ := tcp_prepare_made now related
  exact ⟨out, next, events, run, kept⟩

/-- A TCP host keeps the open relation, with the names settled as `settled` says. -/
theorem tcp_meets_open_resolution {settled : Nat → Nat → Prop}
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    MeetsRfc (tcpTakes mem) {call := inPlaceCall mem, admits := fun _ => tcpAdmits deviceMtu}
      (openResolutionForm config deviceMtu key cookieKey settled) tcpReading TcpProtoSpec.maxIpPayload tcpBack
      (fun _ _ => True) (OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have base := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_strict (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) laws config key lasting
  have clock (l : List (CallsEv Msg)) (now : U64) :
      (openResolutionForm config deviceMtu key cookieKey settled).clock l now =
        (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled).clock l now :=
    resolution_clock l now
  have latest (l : List (CallsEv Msg)) :
      (openResolutionForm config deviceMtu key cookieKey settled).latest l =
        (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled).latest l :=
    resolution_latest l
  refine {
    kept := open_resolution_kept
    arrive := ?_
    call := ?_
    pull := ?_
    header := ?_
    want := ?_
    prepare := ?_
    unblocked := fun rel => tcp_resolution_unblocked rel lasting
    wake := ?_
    progress := ?_ }
  · intro s log h now b rel evidence
    obtain ⟨answer, next, result, hands, steps⟩ := base.arrive now b rel.named evidence
    have done := TcpEffect.takes_arrive_answer_done mem result
    subst answer
    refine ⟨.Done, next, result, hands, ?_⟩
    rcases steps with delivered | untaken
    · obtain ⟨es, step⟩ := delivered
      have active := step.1 (by intro held; cases held)
      have nextRel := rel.of_rowsKept active rfl ((RowsKept.refl s).of_arrive (laws := laws) result)
        ((TcpLayerNoHangs.keeps_fixed s).arrive ⟨_, _, rel.1⟩ (.refl _) result).runs (by simp [answer])
      refine Or.inl ⟨es, fun _ => nextRel, ?_, ?_, ?_, ?_⟩
      · rw [clock]; exact step.2.1
      · rw [clock]; exact nextRel.onTime step.2.2.1
      · intro held
        cases held
      · intro x up
        cases up
    · obtain ⟨_, owes, control, es, related, atTime, onTime⟩ := untaken
      have nextRel := rel.of_rowsKept related rfl ((RowsKept.refl s).of_arrive (laws := laws) result)
        ((TcpLayerNoHangs.keeps_fixed s).arrive ⟨_, _, rel.1⟩ (.refl _) result).runs (by simp)
      refine Or.inr ⟨rfl, owes, control, es, nextRel, ?_, ?_⟩
      · rw [clock]; exact atTime
      · rw [clock]; exact nextRel.onTime onTime
  · intro s log h now q admits rel
    obtain ⟨answer, next, es, result, kept, atTime, onTime⟩ := base.call now q admits rel.named
    obtain ⟨_, _, inv, _⟩ := rel.1.witness
    have rows := callRows_in_place laws (inv.1.count_ok.imp fun _ found => found.1) result
    have nextRel := rel.of_ordinary kept rfl (·.of_waiterKept (.of_callRows rows))
      (·.of_callRows · inv.1.gen_mono rows)
      (.of_crossed rfl rel.1.kept kept.1.kept (by simp)) (rel.skips_of_silent kept.1)
      (TcpLayerNoHangs.call_fixed rel.1 result (.refl s)).runs
    simp only [clock]
    exact ⟨answer, next, es, result, nextRel, atTime, nextRel.onTime onTime⟩
  · intro s log h now rel
    obtain ⟨p, next, es, run, kept, atTime, onTime, refused⟩ := base.pull now rel.named
    have nextRel := rel.of_rowsKept kept (by cases p <;> rfl) ((RowsKept.refl s).of_pull laws run)
      ((TcpLayerNoHangs.keeps_fixed s).pull ⟨_, _, rel.1⟩ (.refl _) run).runs
      (by cases p <;> simp [pulled]) (by cases p <;> rfl)
    simp only [clock]
    refine ⟨p, next, es, run, nextRel, atTime, nextRel.onTime onTime, fun x up why back => ?_⟩
    obtain ⟨last, es', run', kept', atTime', onTime'⟩ := refused x up why back
    subst up
    have same : last = next :=
      (Library.ok_inj ((TcpEffect.Tcp.takes_refused_eq mem next now why).symm.trans run')).symm
    have split : h ++ [.up (.record x), .above (.refusal why)] =
        (h ++ pulled (.Up x)) ++ [.above (.refusal why)] := by
      simp only [pulled, List.append_assoc, List.singleton_append]
    rw [split] at kept' ⊢
    have lastRel := nextRel.of_rowsKept kept' rfl (.of_rows (congrArg Tcp.rows same))
      (congrArg (fun t : Tcp M Bf Rn Rw Ow => TcpLayerSackInv.tablePlaces mem t.rows) same)
    exact ⟨last, es', run', lastRel, atTime', lastRel.onTime onTime'⟩
  · intro s log h rq _
    cases rq
  · intro s log h now rq _
    cases rq
  · intro s log h now rel
    obtain ⟨o, prepared, es, read, kept, atTime, send, quiet⟩ := base.prepare now rel.named
    have preparedRel := rel.of_rowsKept (es := es) (crossed := [])
      (by simpa only [List.append_nil] using kept) rfl ((RowsKept.refl s).of_prepare (laws := laws) read)
      ((TcpLayerNoHangs.keeps_fixed s).prepare ⟨_, _, rel.1⟩ (.refl _) read).runs
    simp only [List.append_nil] at preparedRel
    simp only [clock]
    refine ⟨o, prepared, es, read, preparedRel, atTime, ?_, ?_⟩
    · intro hd selected
      subst o
      obtain ⟨bound, sized, onTime, -, -, deferred⟩ := send hd rfl
      refine ⟨bound, sized, preparedRel.onTime onTime, ?_, ?_, ?_⟩
      · intro out len
        obtain ⟨next, out', es', run, sameLen, kept', atTime', onTime', told, skips⟩ :=
          emitted_told lasting rel.1 read kept out len
        have rows := RowsRel.of_emit (laws := laws) rel.1.toRel read len run
        have nextRel := preparedRel.of_ordinary kept' rfl (·.of_waiterKept (.of_done rows)) (·.of_done · rows told)
          (.of_crossed rfl kept.1.kept kept'.1.kept (by simp)) (preparedRel.skips_of_kept skips)
          ((TcpLayerNoHangs.keeps_fixed prepared).emit ⟨_, _, preparedRel.1⟩ (.refl _) run).runs
        exact ⟨next, out', es', run, sameLen, nextRel, atTime', nextRel.onTime onTime'⟩
      · intro why
        obtain ⟨next, es', ⟨run, kept', atTime', onTime'⟩, told, due, skips⟩ :=
          refused_told (why := why) lasting rel.1 read kept
        have rows := RowsRel.of_unsent (laws := laws) rel.1.toRel read kept.1.toRel run
        have nextRel := preparedRel.of_ordinary kept' rfl (·.of_waiterKept (.of_done rows)) (·.of_done · rows told) due
          (preparedRel.skips_of_kept skips) ((TcpLayerNoHangs.keeps_fixed prepared).unsent ⟨_, _, preparedRel.1⟩ (.refl _) run).runs
        exact ⟨next, es', run, nextRel, atTime', nextRel.onTime onTime'⟩
      · obtain ⟨next, es', run, ⟨kept', defers⟩, atTime', onTime'⟩ := deferred
        have nextRel := preparedRel.of_rowsKept kept' rfl
          ((RowsKept.refl prepared).of_deferred (laws := laws) rel.1.toRel read run)
          (TcpLayerNoHangs.deferred_fixed laws (.refl prepared) run).runs
        exact ⟨next, es', run, ⟨nextRel, by rw [clock]; exact defers⟩, atTime', nextRel.onTime onTime'⟩
    · intro none
      obtain ⟨onTime, wake⟩ := quiet none
      refine ⟨preparedRel.onTime onTime, fun done => ?_⟩
      obtain ⟨due, finish⟩ := wake done
      refine ⟨due, fun w read last recovered => ?_⟩
      obtain ⟨suffix, own, time, finished, _⟩ := recovered
      rw [latest] at time
      exact ⟨finish w read last ⟨suffix, own, time, finished⟩, (open_resolution_kept preparedRel).allowed.2⟩
  · intro s log h rel
    obtain ⟨w, run, deadline⟩ := base.wake rel.named
    refine ⟨w, run, ?_⟩
    rintro ⟨suffix, own, time, finish, _⟩ t missed
    rw [latest] at time
    exact deadline ⟨suffix, own, time, finish⟩ t
      (fun recoverable => missed (recoverable_open rel.1 (open_resolution_kept rel).allowed recoverable))
  · obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ := base.progress
    exact ⟨rank, burst,
      fun now s rel => taken now s rel.named,
      fun now s rel => empty now s rel.named,
      fun now s rel => prepare now s rel.named,
      (by intro s l h now s' s'' w rel; simp only [clock]; exact poll now s' s'' w rel.named),
      fun now hd s out next out' rel => emit now hd s out next out' rel.named,
      fun now hd s why next rel => unsent now hd s why next rel.named⟩

#print axioms tcp_meets_open_resolution

end TcpLayerTopJoin
