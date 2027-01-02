import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.AfterPrepare
import RfcFormTcpInPlace
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.TakesRefused
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Join.ArrivePairs
import TcpLayer.Top.Join.OpeningWaitsArrive
import TcpLayer.Top.Join.OpeningWaitsCall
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

/-- `emit` writes the segment that `prepare` offered, and keeps the open relation. -/
theorem OpenResolutionRelOf.emitted {settled : Nat → Nat → Prop} (lasting : Lasting settled) {s prepared : Tcp M Bf Rn Rw Ow}
    {log es : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (read : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, prepared))
    (after : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled prepared (log ++ es) h)
    (out : Slice U8) (len : out.length = hd.len.val) :
    let form := openResolutionForm config deviceMtu key cookieKey settled
    ∃ next out' es', (tcpTakes mem).LayerInst.emit prepared now out = ok (next, out') ∧ out'.length = hd.len.val ∧
      OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next (log ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      form.At (form.clock (log ++ es) now) es' ∧
      OnTime form (log ++ es) es' (form.clock (log ++ es) now) (form.clock (log ++ es) now) ∧
      SegmentKept mem prepared config key cookieKey deviceMtu (log ++ es) es' := by
  intro form
  have clock : form.clock (log ++ es) now = _ := resolution_clock (log ++ es) now
  obtain ⟨next, out', es', run, sameLen, kept, atTime, onTime, told, skips, owed⟩ :=
    emitted_told lasting rel.1 read after.named out len
  have rows := RowsRel.of_emit (laws := laws) rel.1.toRel read len run
  have nextRel := after.of_ordinary kept.1 kept.2.1 rfl (·.of_waiterKept (.of_done rows)) (·.of_done · rows told)
    (.of_crossed rfl after.1.kept kept.1.kept (by simp)) (after.skips_of_kept skips.skips)
    (after.leads.sends skips kept.2.2
      (after.leads.waits.owed_after after.1 kept.1 (by simp [MayOpen]) owed (rows.connections fun same => ⟨same.held, same.pair⟩))
      (after.leads.known.kept after.1 kept.1
        (TcpTop.NumbersKept.of_emit (scope := ⟨0, False, True, False⟩) laws run).settled (by simp)))
  exact ⟨next, out', es', run, sameLen, nextRel, by rw [clock]; exact atTime, by rw [clock]; exact nextRel.onTime onTime, skips⟩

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
    obtain ⟨next, es, ev, result, ⟨after, retired⟩, atTime, onTime, how⟩ :=
      TcpLayerTopAssemblyDischarges.arrive_taken_or_left now b rel.1 evidence rel.2.1.released rel.leads.free
    have rows := (RowsKept.refl s).of_arrive (laws := laws) result
    have free := rel.leads.free.of_arrive rel.1 TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus rel.2.1.released result
    have nextRel (shape : ev = .below b ∨ ev = .offered b) :
        OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next (log ++ es) (h ++ [ev]) := by
      have none_ : ∀ a ∈ tookAbove tcpReading h [ev], a = .call 0 .abort := by
        rcases shape with rfl | rfl <;> simp [tookAbove]
      have named := rel.named.of_quiet (·.toRel) lasting after none_ rows.holders free atTime
      refine rel.of_silent after named.2.1 ?_ rows free
        (rel.leads.waits.of_arrive rel.leads.known TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus rel.1 after shape atTime
          result)
        (rel.leads.known.of_arrive TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus rel.1 after shape result) retired ?_ ?_
      all_goals rcases shape with rfl | rfl <;> simp [crossedResolution, downs]
    refine ⟨.Done, next, result, trivial, ?_⟩
    rcases how with rfl | ⟨rfl, held, control, _⟩
    · have related := nextRel (.inl rfl)
      exact .inl ⟨es, fun _ => related, by rw [clock, strict_clock]; exact atTime,
        by simpa only [clock, strict_clock] using related.onTime (onTime_strict related.named.2.1.refused onTime),
        nofun, nofun⟩
    · have related := nextRel (.inr rfl)
      exact .inr ⟨rfl, .inr held, control, es, related,
        by rw [clock, strict_clock]; exact atTime,
        by simpa only [clock, strict_clock] using related.onTime (onTime_strict related.named.2.1.refused onTime)⟩
  · intro s log h now q admits rel
    obtain ⟨answer, next, es, result, kept, atTime, onTime⟩ := base.call now q admits rel.named
    obtain ⟨_, _, inv, _⟩ := rel.1.witness
    obtain ⟨rows, markers⟩ := callRows_in_place_with_markers laws (inv.1.count_ok.imp fun _ found => found.1) result
    have nextRel := rel.of_ordinary kept.1 kept.2.1 rfl (·.of_waiterKept (.of_callRows rows))
      (·.of_callRows · inv.1.gen_mono rows markers)
      (.of_crossed rfl rel.1.kept kept.1.kept (by simp)) (rel.skips_of_silent kept.1)
      (rel.leads_of_silent kept.1 kept.2.2 (rel.leads.waits.of_call rel.1 result kept.1 rows)
        (rel.leads.known.of_call rel.1 result kept.1))
    simp only [clock]
    exact ⟨answer, next, es, result, nextRel, atTime, nextRel.onTime onTime⟩
  · intro s log h now rel
    obtain ⟨p, next, es, run, kept, atTime, onTime, refused⟩ := base.pull now rel.named
    obtain ⟨_, _, inv, _⟩ := rel.1.witness
    obtain ⟨_, counted, _⟩ := inv.1.count_ok
    have stable := (RowsRel.of_pull laws run).mono
      (S := fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
      (fun _ _ _ ⟨_, same⟩ => by subst same; rfl)
    have host := TcpLayerNoHangs.pull_kept (scope := .still) laws counted (.refl _) run
    have nextRel := rel.of_rowsKept kept.1 kept.2.1 (by cases p <;> rfl) ((RowsKept.refl s).of_pull laws run)
      (.stays (host.stays id)) (TcpTop.NumbersKept.of_kept host).settled (.of_stable stable)
      (by cases p <;> simp [pulled]) (by cases p <;> rfl) (by cases p <;> simp [pulled, MayOpen])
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
    have lastRel := nextRel.of_rowsKept kept'.1 kept'.2.1 rfl (.of_rows (congrArg Tcp.rows same))
      (.stays (same ▸ .of_same rfl rfl rfl)) (.of_rows (congrArg Tcp.rows same)) (.of_rows (congrArg Tcp.rows same))
    exact ⟨last, es', run', lastRel, atTime', lastRel.onTime onTime'⟩
  · intro s log h rq _
    cases rq
  · intro s log h now rq _
    cases rq
  · intro s log h now rel
    obtain ⟨o, prepared, es, read, after, made, cleared, send, quiet⟩ :=
      TcpLayerTopAssemblyDischarges.phaseFourTimersPlus.prepare_step now rel.1
    have rows := (RowsKept.refl s).of_prepare (laws := laws) read
    obtain ⟨_, _, inv, _⟩ := rel.1.witness
    obtain ⟨_, counted, _⟩ := inv.1.count_ok
    have kept : WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu)
        prepared (log ++ es) h := by
      simpa only [List.append_nil] using rel.named.of_quiet (xs := []) (·.toRel) lasting
        (by simpa only [List.append_nil] using after) (by simp [tookAbove]) rows.holders
          (rel.leads.free.of_rows rel.pairsOnce rows.pairs) made.at
    have host := TcpLayerNoHangs.prepare_kept (scope := .still) laws counted read (Nat.zero_le _) (.refl _)
    have preparedRel := rel.of_rowsKept (es := es) (crossed := [])
      (by simpa only [List.append_nil] using after) kept.2.1 rfl rows
      (.stays (host.stays id)) (TcpTop.NumbersKept.of_kept host).settled cleared
    simp only [List.append_nil] at preparedRel
    simp only [clock, strict_clock]
    refine ⟨o, prepared, es, read, preparedRel, made.at, ?_, ?_⟩
    · intro hd selected
      subst o
      obtain ⟨bound, sized, onTime, -⟩ := send hd rfl
      refine ⟨bound, sized, preparedRel.onTime (onTime_strict kept.2.1.refused onTime), ?_, ?_, ?_⟩
      · intro out len
        obtain ⟨next, out', es', run, sameLen, nextRel, atTime', onTime', -⟩ := rel.emitted lasting read preparedRel out len
        rw [clock, strict_clock] at atTime' onTime'
        exact ⟨next, out', es', run, sameLen, nextRel, atTime', onTime'⟩
      · intro why
        obtain ⟨next, es', ⟨run, kept', atTime', onTime'⟩, told, due, skips, owed⟩ :=
          refused_told (why := why) lasting rel.1 read kept
        have rows := RowsRel.of_unsent (laws := laws) rel.1.toRel read kept.1.toRel run
        have nextRel := preparedRel.of_ordinary kept'.1 kept'.2.1 rfl (·.of_waiterKept (.of_done rows)) (·.of_done · rows told) due
          (preparedRel.skips_of_kept skips.skips)
          (preparedRel.leads.sends skips kept'.2.2
            (preparedRel.leads.waits.owed_after preparedRel.1 kept'.1 (by simp [MayOpen]) owed
              (rows.connections fun same => ⟨same.held, same.pair⟩))
            (preparedRel.leads.known.kept preparedRel.1 kept'.1
              (TcpTop.NumbersKept.of_unsent (scope := ⟨0, False, True, False⟩) laws preparedRel.1.counted run).settled (by simp)))
        exact ⟨next, es', run, nextRel,
          by rw [strict_clock] at atTime'; exact atTime',
          nextRel.onTime (by simpa only [strict_clock] using onTime')⟩
      · obtain ⟨next, run, after', atTime', onTime', owed⟩ :=
          TcpLayerTopRowsInvPlusPrepare.deferred_after_prepare_plus now rel.1 read after preparedRel.1
        have stable := RowsRel.of_prepared_deferred (laws := laws) rel.1.toRel read run
        have keptRows : RowsKept mem prepared next := stable.mono fun _ _ _ step => step.1
        have kept' := kept.of_quiet (·.toRel) lasting (recordDeferred now after') (by simp [tookAbove])
          keptRows.holders (kept.2.2.of_rows kept.1.pairsOnce keptRows.pairs) atTime'
        have nextRel := preparedRel.of_rowsKept kept'.1 kept'.2.1 rfl keptRows owed
          (TcpTop.NumbersKept.of_deferred (scope := .still) laws preparedRel.1.counted run).settled
          (.of_stable (stable.mono fun _ _ _ step => step.2))
        exact ⟨next, _, run, DeferredThen.plain (fun _ bad => bad) nextRel, atTime',
          nextRel.onTime (onTime_strict kept'.2.1.refused onTime')⟩
    · intro none
      obtain ⟨onTime, wake⟩ := quiet none
      refine ⟨preparedRel.onTime (onTime_strict kept.2.1.refused onTime), fun done => ?_⟩
      obtain ⟨due, finish⟩ := wake done
      refine ⟨due, fun w read last recovered => ?_⟩
      obtain ⟨suffix, own, time, finished, _⟩ := recovered
      rw [latest, strict_latest] at time
      obtain ⟨reads, owed, reports, ordered, icmp, throttle, path, _, closes⟩ :=
        finish w read last (form_recoverable_weaken (settled := settled) ⟨suffix, own, time, finished⟩)
      exact ⟨⟨reads, owed, reports, ordered, icmp, throttle, path, kept.2.1.refused, closes⟩,
        (open_resolution_kept preparedRel).allowed.2⟩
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
