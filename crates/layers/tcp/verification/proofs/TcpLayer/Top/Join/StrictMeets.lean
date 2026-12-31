import RfcFormTcpInPlace
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.TakesRefused
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers
import TcpLayer.Top.Calls.InvSteps
import TcpLayer.Top.Join.ArrivePairs
import TcpLayer.Top.Join.QuietStep
import TcpLayer.Top.Join.ReceiveMeets
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionEmit
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.StrictForm

/-! # From the steps of the host to the strict form

`meets_strict`: the steps of the host on its invariant `TcpTopInvPlus`, which are over the form with every name
settled, meet the form that says which names were settled, on that invariant with the names beside it (`WithNames`).
An arrival (`arrive`) and a RECEIVE (`receive`) come as premises, since both read more than the invariant. The strict
form asks one fact of a RECEIVE: the host refuses it by itself only when no row of the named generation is there. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopAssemblyDischarges (call_step_plus phaseFourTimersPlus tickDeferredReceiptPlus)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}

local notation "Carried" => TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu

theorem meets_strict
    (lasting : Lasting settled)
    (arrive : ∀ {s l h} (now : U64) (b : Bl), WithNames mem settled Carried s l h → tcpArrivalEvidence deviceMtu b →
      ∃ s' es ev, (tcpTakes mem).arrive s now b = ok (.Done, s') ∧ Carried s' (l ++ es) (h ++ [ev]) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
        (ev = .below b ∨ ev = .offered b ∧ HeldBack (tcpTakes mem) s now ∧
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).controlOnly l
            (tcpReading.below (downs h) (.record b))))
    (receive : ReceiveMeets mem config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      (WithNames mem settled Carried) Carried) :
    MeetsRfc (tcpTakes mem) { call := inPlaceCall mem, admits := fun _ => tcpAdmits deviceMtu }
      (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled) tcpReading
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (WithNames mem settled Carried)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have counted : ∀ {s l h}, Carried s l h →
      ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
    intro s l h rel
    obtain ⟨_, _, rows, _⟩ := rel.toRel.witness
    exact rows.count_ok.imp fun _ found => found.1
  have quiet : ∀ {s s' l es h xs}, WithNames mem settled Carried s l h → Carried s' (l ++ es) (h ++ xs) →
      (∀ a ∈ tookAbove tcpReading h xs, a = .call 0 .abort) → HoldersKept mem s s' → TcpLayerTopRowsInvPlus.PairsFree mem s' → ∀ {t},
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es →
      WithNames mem settled Carried s' (l ++ es) (h ++ xs) :=
    fun before after none_ rows free _ timed => before.of_quiet (fun rel => rel.toRel) lasting after none_ rows free timed
  have time : ∀ {s l es h t t'}, WithNames mem settled Carried s (l ++ es) h →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t' →
      OnTime (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled)
        l es t t' := fun after onTime => onTime_strict after.2.1.refused onTime
  refine {
    kept := fun rel => kept_strict rel.1.toRel.kept rel.2.1.refused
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
    obtain ⟨s', es, ev, run, after, atTime, onTime, how⟩ := arrive now b rel evidence
    have rows := (RowsKept.refl s).of_arrive (laws := laws) run
    have next := quiet rel after (by rcases how with rfl | ⟨rfl, -⟩ <;> simp [tookAbove]) rows.holders
      (rel.2.2.of_arrive rel.1 tickDeferredReceiptPlus rel.2.1.released run) atTime
    refine ⟨.Done, s', run, trivial, ?_⟩
    simp only [strict_clock]
    rcases how with rfl | ⟨rfl, held, control⟩
    · exact .inl ⟨es, fun _ => next, atTime, time next onTime, nofun, nofun⟩
    · exact .inr ⟨trivial, .inr held, control, es, next, atTime, time next onTime⟩
  · intro s l h now q admitted rel
    simp only [strict_clock]
    have step : ∃ x s' es, inPlaceCall mem s now q = ok (x, s') ∧
        Carried s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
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
      · obtain ⟨x, s', es, run, after, atTime, onTime⟩ := call_step_plus now q admitted is rel.1
        exact ⟨x, s', es, run, after, atTime, onTime, fun nm count same => (is ⟨nm, count, same⟩).elim⟩
    obtain ⟨x, s', es, run, after, atTime, onTime, free⟩ := step
    have rows := callRows_in_place laws (counted rel.1) run
    have next : WithNames mem settled Carried s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) :=
      ⟨after, rel.2.1.of_call lasting rel.1.toRel after.toRel rows free
        (rel.2.1.opened.of_call rel.1.toRel after.toRel run atTime), rel.2.2.of_callRows rel.1.pairsOnce rows⟩
    exact ⟨x, s', es, run, next, atTime, time next onTime⟩
  · intro s l h now rel
    simp only [strict_clock]
    obtain ⟨p, s', es, run, after, atTime, onTime, refused⟩ := TcpLayerTopRowsInvPlusHost.pull_step_plus now rel.1
    have rows := (RowsKept.refl s).of_pull laws run
    have next := quiet rel after (by cases p <;> simp [tookAbove, pulled]) rows.holders
      (rel.2.2.of_rows rel.1.pairsOnce rows.pairs) atTime
    refine ⟨p, s', es, run, next, atTime, time next onTime, fun x up why back => ?_⟩
    obtain ⟨s'', es', run', after', atTime', onTime'⟩ := refused x up why back
    subst up
    have same : s'' = s' := (Library.ok_inj ((TcpEffect.Tcp.takes_refused_eq mem s' now why).symm.trans run')).symm
    have split : h ++ [.up (.record x), .above (.refusal why)] =
        (h ++ pulled (.Up x)) ++ [.above (.refusal why)] := by
      simp only [pulled, List.append_assoc, List.singleton_append]
    rw [split] at after' ⊢
    have next' := quiet next after' (by simp [tookAbove, tcpReading]) (RowsKept.of_rows (congrArg Tcp.rows same)).holders
      (same ▸ next.2.2) atTime'
    exact ⟨s'', es', run', next', atTime', time next' onTime'⟩
  · intro s l h rq _
    cases rq
  · intro s l h now rq _
    cases rq
  · intro s l h now rel
    simp only [strict_clock, strict_latest]
    obtain ⟨o, prepared, es, read, after, atTime, send, nothing⟩ := prepare_of_plain (Rel := Carried)
      (r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (rd := tcpReading)
      (sizedDown := fun _ _ => True) (allowLowerWait := false) (fun _ defers => defers)
      (fun _ _ _ _ kept => { kept with kept := kept.kept.deferred fun _ => rfl })
      (by
        obtain ⟨o, chosen, es, run, kept, made, _, rest⟩ := phaseFourTimersPlus.prepare_step now rel.1
        exact ⟨o, chosen, es, run, kept, made.at, rest⟩)
    have next : WithNames mem settled Carried prepared (l ++ es) h := by
      have rows := (RowsKept.refl s).of_prepare (laws := laws) read
      simpa only [List.append_nil] using quiet (xs := []) rel (by simpa only [List.append_nil] using after)
        (by simp [tookAbove]) rows.holders (rel.2.2.of_rows rel.1.pairsOnce rows.pairs) atTime
    refine ⟨o, prepared, es, read, next, atTime, ?_, ?_⟩
    · intro hd selected
      subst selected
      obtain ⟨bound, sized, onTime, emit, unsent, deferred⟩ := send hd rfl
      refine ⟨bound, sized, time next onTime, ?_, ?_, ?_⟩
      · intro out len
        obtain ⟨s'', out', es', run, sameLen, after', atTime', onTime'⟩ := emit out len
        have rows := RowsRel.of_emit (laws := laws) rel.1.toRel read len run
        have next' := quiet next after' (by simp [tookAbove]) (rows.mono fun _ _ _ => SegmentDone.held)
          (next.2.2.of_rows next.1.pairsOnce (rows.mono fun _ _ _ => (·.pair))) atTime'
        exact ⟨s'', out', es', run, sameLen, next', atTime', time next' onTime'⟩
      · intro why
        obtain ⟨s'', es', run, after', atTime', onTime'⟩ := unsent why
        have rows := RowsRel.of_unsent (laws := laws) rel.1.toRel read after.toRel run
        have next' := quiet next after' (by simp [tookAbove]) (rows.mono fun _ _ _ => SegmentDone.held)
          (next.2.2.of_rows next.1.pairsOnce (rows.mono fun _ _ _ => (·.pair))) atTime'
        exact ⟨s'', es', run, next', atTime', time next' onTime'⟩
      · obtain ⟨s'', es', run, ⟨after', defers⟩, atTime', onTime'⟩ := deferred
        have rows := (RowsKept.refl prepared).of_deferred laws run
        have next' := quiet next after' (by simp [tookAbove]) rows.holders
          (next.2.2.of_rows next.1.pairsOnce rows.pairs) atTime'
        exact ⟨s'', es', run, ⟨next', by rw [strict_clock]; exact defers⟩, atTime', time next' onTime'⟩
    · intro none_
      obtain ⟨onTime, wake⟩ := nothing none_
      refine ⟨time next onTime, fun done => ?_⟩
      obtain ⟨due, finish⟩ := wake done
      refine ⟨due, fun w read last recoverable => ?_⟩
      have done := finish w read last (form_recoverable_weaken recoverable)
      exact ⟨done.1, done.2.1, done.2.2.1, done.2.2.2.1, done.2.2.2.2.1, done.2.2.2.2.2.1,
        done.2.2.2.2.2.2.1, next.2.1.refused, done.2.2.2.2.2.2.2.2⟩
  · intro s l h rel
    obtain ⟨s', run, after⟩ := phaseFourTimersPlus.unblocked_step rel.1
    obtain ⟨_, count⟩ := counted rel.1
    have rows := (RowsKept.refl s).of_unblocked laws count run
    refine ⟨s', run, after, ?_, rel.2.2.of_rows rel.1.pairsOnce rows.pairs⟩
    simpa only [List.append_nil] using rel.2.1.of_holders (es := []) lasting (by simp)
      (fun _ => not_nameGiven_nil) (fun _ _ => .nil) (fun _ => NoneGiveUp.nil.unreleased) rows.holders
      (by simpa only [List.append_nil] using rel.2.1.opened)
  · intro s l h rel
    simp only [strict_latest]
    obtain ⟨w, run, deadline⟩ := phaseFourTimersPlus.wake_step rel.1
    refine ⟨w, run, fun recoverable t missed => ?_⟩
    exact deadline (form_recoverable_weaken recoverable) t fun wider =>
      missed (form_recoverable_strict wider rel.2.1.refused)
  · obtain ⟨taken, empty, prepare, poll, emit, unsent⟩ := phaseFourTimersPlus.progress_step (mem := mem) (laws := laws)
      (config := config) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    exact ⟨_, _,
      fun now s' rel => taken now s' rel.1,
      fun now s' rel => empty now s' rel.1,
      fun now s' rel => prepare now s' rel.1,
      fun now s' s'' w rel => by simp only [strict_clock]; exact poll now s' s'' w rel.1,
      fun now hd s' out s'' out' rel => emit now hd s' out s'' out' rel.1,
      fun now hd s' f s'' rel => unsent now hd s' f s'' rel.1⟩

#print axioms meets_strict

end TcpLayerTopJoin
