import RfcFormTcpInPlace
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.TakesRefused
import TcpLayer.Top.Join.ReceiveMeets
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.StrictForm

/-! # From the wide form to the strict one, for a whole host

`meets_strict`: a host that meets the form with every name settled, on a relation that
gives the host's invariant and for every call but RECEIVE, meets the form that says which
names were settled, on that relation with the names beside it (`WithNames`), for RECEIVE
too. The RECEIVE comes as a premise (`receive`), with the one fact the strict form asks of
it: the host refuses it by itself only when no row of the named generation is there. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

variable {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}

include laws in
theorem meets_strict
    {Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop}
    {admits : Tcp M Bf Rn Rw Ow → HostQ → Prop}
    (toRel : ∀ {s l h}, Rel s l h → TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (lasting : Lasting settled)
    (wide : MeetsRfc (tcpTakes mem)
      { call := inPlaceCall mem, admits := fun s q => admits s q ∧ ¬ IsReceive q }
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) Rel
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)))
    (receive : ReceiveMeets mem config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      (WithNames mem settled Rel) Rel) :
    MeetsRfc (tcpTakes mem) { call := inPlaceCall mem, admits }
      (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled) tcpReading
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (WithNames mem settled Rel)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have counted : ∀ {s l h}, Rel s l h →
      ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
    intro s l h rel
    obtain ⟨_, _, rows, _⟩ := (toRel rel).witness
    exact rows.count_ok.imp fun _ found => found.1
  -- A step with no call of the program in it, from who holds its rows after it.
  have quiet : ∀ {s s' l es h xs}, WithNames mem settled Rel s l h → Rel s' (l ++ es) (h ++ xs) →
      (∀ a ∈ tookAbove tcpReading h xs, a = .call 0 .abort) → HoldersKept mem s s' → ∀ {t},
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es →
      WithNames mem settled Rel s' (l ++ es) (h ++ xs) := fun before after none_ rows _ timed =>
    ⟨after, before.2.of_quiet lasting (toRel before.1).kept (toRel after).kept
      (toRel after).only_logged none_ rows (before.2.opened.of_quiet (toRel before.1).kept (toRel after) none_ timed)⟩
  have time : ∀ {s l es h t t'}, WithNames mem settled Rel s (l ++ es) h →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t' →
      OnTime (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled)
        l es t t' := fun after onTime => onTime_strict after.2.refused onTime
  refine {
    kept := fun rel => kept_strict (toRel rel.1).kept rel.2.refused
    arrive := ?_
    call := ?_
    pull := ?_
    header := ?_
    want := ?_
    prepare := ?_
    unblocked := ?_
    wake := ?_
    progress := ?_ }
  · intro s l h now b rel evidence
    obtain ⟨a, s', run, hands, steps⟩ := wide.arrive now b rel.1 evidence
    obtain rfl := TcpEffect.takes_arrive_answer_done mem run
    have rows : HoldersKept mem s s' := ((RowsKept.refl s).of_arrive (laws := laws) run).holders
    refine ⟨.Done, s', run, hands, ?_⟩
    simp only [strict_clock]
    rcases steps with ⟨es, after, atTime, onTime, _, _⟩ | ⟨_, owes, control, es, after, atTime, onTime⟩
    · have next := quiet rel (after (by intro held; cases held)) (by simp [tookAbove, answer]) rows atTime
      exact .inl ⟨es, fun _ => next, atTime, time next onTime, (fun held => by cases held),
        fun _ up => by cases up⟩
    · have next := quiet rel after (by simp [tookAbove]) rows atTime
      exact .inr ⟨trivial, owes, control, es, next, atTime, time next onTime⟩
  · intro s l h now q admitted rel
    simp only [strict_clock]
    have step : ∃ x s' es, inPlaceCall mem s now q = ok (x, s') ∧
        Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
        ∀ nm count, q.1 = .ReceiveRead nm count → ∀ e ∈ es, e.receiveQuiet = false → es = [e] ∧ ∀ row,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
          TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ HostForm.names (toHostLog l) := by
      by_cases is : IsReceive q
      · obtain ⟨c, data⟩ := q
        obtain ⟨nm, count, rfl⟩ := is
        obtain ⟨x, s', es, _, run, after, atTime, onTime, free⟩ := receive now nm count data rel
        refine ⟨x, s', es, run, after, atTime, onTime, fun nm' count' same => ?_⟩
        injection same with sameName
        subst sameName
        exact free
      · obtain ⟨x, s', es, run, after, atTime, onTime⟩ := wide.call now q ⟨admitted, is⟩ rel.1
        exact ⟨x, s', es, run, after, atTime, onTime, fun nm count same => (is ⟨nm, count, same⟩).elim⟩
    obtain ⟨x, s', es, run, after, atTime, onTime, free⟩ := step
    have next : WithNames mem settled Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) :=
      ⟨after, rel.2.of_call lasting (toRel rel.1) (toRel after)
        (callRows_in_place laws (counted rel.1) run) free
        (rel.2.opened.of_call (toRel rel.1) (toRel after) run atTime)⟩
    exact ⟨x, s', es, run, next, atTime, time next onTime⟩
  · intro s l h now rel
    simp only [strict_clock]
    obtain ⟨p, s', es, run, after, atTime, onTime, refused⟩ := wide.pull now rel.1
    obtain ⟨_, count⟩ := counted rel.1
    have next := quiet rel after (by cases p <;> simp [tookAbove, pulled])
      ((RowsKept.refl s).of_pull laws count run).holders atTime
    refine ⟨p, s', es, run, next, atTime, time next onTime, fun x up why back => ?_⟩
    obtain ⟨s'', es', run', after', atTime', onTime'⟩ := refused x up why back
    subst up
    have same : s'' = s' := (Library.ok_inj ((TcpEffect.Tcp.takes_refused_eq mem s' now why).symm.trans run')).symm
    have split : h ++ [.up (.record x), .above (.refusal why)] =
        (h ++ pulled (.Up x)) ++ [.above (.refusal why)] := by
      simp only [pulled, List.append_assoc, List.singleton_append]
    rw [split] at after' ⊢
    have next' := quiet next after' (by simp [tookAbove, tcpReading]) (RowsKept.of_rows (congrArg Tcp.rows same)).holders atTime'
    exact ⟨s'', es', run', next', atTime', time next' onTime'⟩
  · intro s l h rq _
    cases rq
  · intro s l h now rq _
    cases rq
  · intro s l h now rel
    simp only [strict_clock, strict_latest]
    obtain ⟨o, prepared, es, read, after, atTime, send, nothing⟩ := wide.prepare now rel.1
    have next : WithNames mem settled Rel prepared (l ++ es) h := by
      have rows := ((RowsKept.refl s).of_prepare (laws := laws) read).holders
      simpa only [List.append_nil] using quiet (xs := []) rel (by simpa only [List.append_nil] using after)
        (by simp [tookAbove]) rows atTime
    refine ⟨o, prepared, es, read, next, atTime, ?_, ?_⟩
    · intro hd selected
      subst selected
      obtain ⟨bound, sized, onTime, emit, unsent, deferred⟩ := send hd rfl
      refine ⟨bound, sized, time next onTime, ?_, ?_, ?_⟩
      · intro out len
        obtain ⟨s'', out', es', run, sameLen, after', atTime', onTime'⟩ := emit out len
        have next' := quiet next after' (by simp [tookAbove])
          ((RowsKept.refl prepared).of_emit (laws := laws) (toRel rel.1) read (toRel after) len run).holders atTime'
        exact ⟨s'', out', es', run, sameLen, next', atTime', time next' onTime'⟩
      · intro why
        obtain ⟨s'', es', run, after', atTime', onTime'⟩ := unsent why
        have next' := quiet next after' (by simp [tookAbove])
          ((RowsRel.of_unsent (laws := laws) (toRel rel.1) read (toRel after) run).mono
            fun _ _ _ => RefusedRow.held) atTime'
        exact ⟨s'', es', run, next', atTime', time next' onTime'⟩
      · obtain ⟨s'', es', run, ⟨after', defers⟩, atTime', onTime'⟩ := deferred
        have next' := quiet next after' (by simp [tookAbove])
          ((RowsKept.refl prepared).of_deferred (laws := laws) (toRel rel.1) read run).holders atTime'
        exact ⟨s'', es', run, ⟨next', by rw [strict_clock]; exact defers⟩, atTime', time next' onTime'⟩
    · intro none_
      obtain ⟨onTime, wake⟩ := nothing none_
      refine ⟨time next onTime, fun done => ?_⟩
      obtain ⟨due, finish⟩ := wake done
      refine ⟨due, fun w read last recoverable => ?_⟩
      have done := finish w read last (form_recoverable_weaken recoverable)
      exact ⟨done.1, done.2.1, done.2.2.1, done.2.2.2.1, done.2.2.2.2.1, done.2.2.2.2.2.1,
        done.2.2.2.2.2.2.1, next.2.refused⟩
  · intro s l h rel
    obtain ⟨s', run, after⟩ := wide.unblocked rel.1
    obtain ⟨_, count⟩ := counted rel.1
    refine ⟨s', run, after, ?_⟩
    have rows := (RowsKept.refl s).of_unblocked laws count run
    simpa only [List.append_nil] using rel.2.of_holders (es := []) lasting (by simp)
      (fun _ => not_nameGiven_nil) (fun _ _ => .nil) (fun _ => NoneGiveUp.nil.unreleased) rows.holders
      (by simpa only [List.append_nil] using rel.2.opened)
  · intro s l h rel
    simp only [strict_latest]
    obtain ⟨w, run, deadline⟩ := wide.wake rel.1
    refine ⟨w, run, fun recoverable t missed => ?_⟩
    exact deadline (form_recoverable_weaken recoverable) t fun wider =>
      missed (form_recoverable_strict wider rel.2.refused)
  · obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ := wide.progress
    exact ⟨rank, burst,
      fun now s' rel => taken now s' rel.1,
      fun now s' rel => empty now s' rel.1,
      fun now s' rel => prepare now s' rel.1,
      fun now s' s'' w rel => by simp only [strict_clock]; exact poll now s' s'' w rel.1,
      fun now hd s' out s'' out' rel => emit now hd s' out s'' out' rel.1,
      fun now hd s' f s'' rel => unsent now hd s' f s'' rel.1⟩

#print axioms meets_strict

end TcpLayerTopJoin
