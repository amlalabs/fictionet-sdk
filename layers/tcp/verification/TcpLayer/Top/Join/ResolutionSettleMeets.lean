import TcpLayer.Top.Join.ResolutionMeets
import TcpLayer.Top.Join.ResolutionCallbacks
import TcpLayer.Top.Join.SettleSpec
import TcpLayer.Lemmas.Seat.SettleKeeps

/-! The open TCP resolution proof with closed-row settlement and addressed
report pulls. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The TCP host API on a device of IP MTU `deviceMtu`, with closed-row
settlement and addressed report pulls. -/
abbrev tcpHostApiWithSettleOn (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) :
    Api (Tcp M Bf Rn Rw Ow) TcpSettleCall TcpSettleAnswer :=
  { call := fun s now q =>
      match q with
      | .inl q₀ => do
          let (a, s') ← inPlaceCall mem s now q₀
          ok (.inl a, s')
      | .inr (.inl at_) => do
          let (did, s') ← Tcp.settle mem s at_
          ok (.inr (.inl did), s')
      | .inr (.inr ()) => do
          let (report, s') ← (tcpTakes mem).pull s now
          ok (.inr (.inr report), s')
    admits := fun _ q =>
      match q with
      | .inl q₀ => tcpAdmits deviceMtu q₀
      | .inr _ => True }

/-- The open TCP relation extended with in-place slot settlement: the extended
log and boundary history satisfy `Kept` for `openResolutionFormWithSettle`, and
the projected base log is related to the native TCP state by
`OpenResolutionRel`. -/
def OpenResolutionRelWithSettle (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (log : List TcpSettleEv)
    (h : List LayerEvSettle) : Prop :=
  Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle log h ∧
    ∃ hBase, OpenResolutionRel mem laws config key cookieKey deviceMtu s (project log) hBase

theorem OpenResolutionRelWithSettle.start {s : Tcp M Bf Rn Rw Ow}
    (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] [])
    (untagged : TcpLayerTop.RowsUntagged mem s.rows) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s [] [] := by
  have hbase := OpenResolutionRel.start initial untagged
  exact ⟨kept_empty_with_settle (open_resolution_kept hbase).allowed, [], hbase⟩

theorem OpenResolutionRelWithSettle.with_too_big {s : Tcp M Bf Rn Rw Ow}
    {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with too_big := next } log h := by
  obtain ⟨hk, hBase, baseRel⟩ := related
  exact ⟨hk, hBase, baseRel.with_too_big next⟩

private theorem step_base
    {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {es : List (CallsEv Msg)}
    {h : List LayerEvSettle} {hBase xs : List LayerEv}
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle log h)
    (baseBefore : OpenResolutionRel mem laws config key cookieKey deviceMtu s (project log) hBase)
    (baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu s'
      (project log ++ es) (hBase ++ xs)) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s'
      (log ++ es.map TcpSettleEv.base) (h ++ xs.map liftEv) := by
  refine ⟨kept_append_base before (open_resolution_kept baseBefore) (open_resolution_kept baseAfter),
    hBase ++ xs, ?_⟩
  simpa only [project_append, project_map_base] using baseAfter

/-- In-place closed-row settlement (`Tcp::settle`) preserves
`OpenResolutionRelWithSettle` at any call time `now`. -/
theorem tcp_settle_keeps_open_resolution
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) (at_ : Usize)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ did next es, Tcp.settle mem s at_ = ok (did, next) ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next
        (log ++ es) (h ++ [.above (.call (.inr (.inl at_))), .up (.answer (.inr (.inl did)))]) ∧
      r.At (r.clock log now) es ∧
      OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨topInv, waits, trace, agrees, accounted⟩ := baseRel
  obtain ⟨did, next, es₀, hrun, _, _, hes, topInv', hOT⟩ := TcpLayerSeat.settle_step at_ topInv
  have hwaits' := TcpLayerSeat.settle_waiters_accounted laws accounted hrun
  have hlatest :
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (project log) =
        r.latest log := by
    rw [settle_latest_eq hk.allowed.2]
    exact (resolution_latest (project log)).symm
  have hClockLe : s.clock.val ≤ r.clock log now := by
    rw [topInv.clock_inv.clock_eq, hlatest]
    exact Nat.le_max_right _ _
  rcases hes with rfl | ⟨nm, rfl, rfl⟩
  · have topInv0 : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (project log) hBase := by
      simpa only [List.append_nil] using topInv'
    have baseRel' : OpenResolutionRel mem laws config key cookieKey deviceMtu next (project log) hBase :=
      ⟨topInv0, waits, trace, agrees, hwaits'⟩
    cases did with
    | false =>
      refine ⟨false, next, [.settleNoop at_.val], hrun,
        ⟨kept_append_settle_noop at_ hk, hBase, ?_⟩,
        settle_at_settleNoop _ at_.val, settle_onTime_settleNoop hk.allowed.2 at_.val _⟩
      simpa only [project_append, project_settleNoop, List.append_nil] using baseRel'
    | true =>
      refine ⟨true, next, [.settleClean at_.val], hrun,
        ⟨kept_append_settle_clean at_ hk, hBase, ?_⟩,
        settle_at_settleClean _ at_.val, settle_onTime_settleClean hk.allowed.2 at_.val _⟩
      simpa only [project_append, project_settleClean, List.append_nil] using baseRel'
  · let t₀ := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (project log)
    have topInv1 : TcpTopInvPlus mem laws config key cookieKey deviceMtu next
        (project log ++ [.flushAbort t₀ nm]) (hBase ++ []) := by
      simpa only [List.append_nil] using topInv'
    have baseRel' : OpenResolutionRel mem laws config key cookieKey deviceMtu next
        (project log ++ [.flushAbort t₀ nm]) hBase := by
      have h0 := OpenResolutionRel.of_ordinary ⟨topInv, waits, trace, agrees, accounted⟩
        topInv1 rfl (fun marks => TcpLayerSeat.settle_waiters_accounted laws marks hrun)
      simpa only [List.append_nil] using h0
    have tLe : t₀ ≤ r.latest log := by
      dsimp only [t₀]
      rw [hlatest]
    have hOT_res := baseRel'.onTime (hOT (r.clock log now) hClockLe)
    refine ⟨true, next, [.settleFlush at_.val t₀ nm], hrun,
      ⟨kept_append_settle_flush at_ t₀ nm hk (open_resolution_kept baseRel').allowed tLe, hBase, ?_⟩,
      settle_at_settleFlush _ at_.val t₀ nm,
      settle_onTime_settleFlush hk.allowed.2 tLe hOT_res⟩
    simpa only [project_append, project_settleFlush] using baseRel'

/-- Ordinary host calls, settlements and report pulls keep the open TCP
resolution relation. -/
theorem tcp_meets_open_resolution_with_settle :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem deviceMtu)
      (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have base := tcp_meets_open_resolution (mem := mem) (laws := laws) (config := config)
    (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
  refine {
    kept := fun rel => rel.1
    arrive := ?_
    call := ?_
    pull := ?_
    header := ?_
    want := ?_
    prepare := ?_
    unblocked := ?_
    wake := ?_
    progress := ?_ }
  · intro s log h now b rel evidence
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨a, s', hrun, hhands, hsteps⟩ := base.arrive now b baseRel evidence
    have hdone := TcpEffect.takes_arrive_answer_done mem hrun
    subst a
    refine ⟨.Done, s', hrun, hhands, ?_⟩
    rcases hsteps with delivered | untaken
    · obtain ⟨es, hactive, hat, hon, _, _⟩ := delivered
      have baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu s'
          (project log ++ es) (hBase ++ [.below b]) :=
        hactive (by intro hc; cases hc)
      refine Or.inl ⟨es.map TcpSettleEv.base,
        (fun _ => step_base hk baseRel baseAfter), ?_, ?_, (fun hc => by cases hc),
        (fun _ hc => by cases hc)⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
    · obtain ⟨_, howes, hctrl, es, baseAfter, hat, hon⟩ := untaken
      refine Or.inr ⟨rfl, howes, hctrl, es.map TcpSettleEv.base,
        step_base hk baseRel baseAfter, ?_, ?_⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
  · intro s log h now q admits rel
    cases q with
    | inl q₀ =>
      obtain ⟨hk, hBase, baseRel⟩ := rel
      obtain ⟨a, s', es, hrun, baseAfter, hat, hon⟩ := base.call now q₀ admits baseRel
      have hcall : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inl q₀) = ok (.inl a, s') := by
        dsimp only [tcpHostApiWithSettleOn]
        change inPlaceCall mem s now q₀ = ok (a, s') at hrun
        rw [hrun, bind_ok]
        rfl
      refine ⟨.inl a, s', es.map TcpSettleEv.base, hcall,
        step_base hk baseRel baseAfter, ?_, ?_⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
    | inr internal =>
      cases internal with
      | inl at_ =>
        obtain ⟨did, next, es, hrun, nextRel, hat, hon⟩ :=
          tcp_settle_keeps_open_resolution now at_ rel
        have hcall : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inr (.inl at_)) =
            ok (.inr (.inl did), next) := by
          dsimp only [tcpHostApiWithSettleOn]
          rw [hrun, bind_ok]
          rfl
        exact ⟨.inr (.inl did), next, es, hcall, nextRel, hat, hon⟩
      | inr request =>
        cases request
        obtain ⟨kept, prior, before⟩ := rel
        obtain ⟨report, next, es, hread, after, timed, deadline, _⟩ := base.pull now before
        refine ⟨.inr (.inr report), next, addressedReportEvents report es, ?_, ?_, ?_, ?_⟩
        · dsimp only [tcpHostApiWithSettleOn]
          dsimp only [tcpTakes] at hread
          rw [hread, bind_ok]
          rfl
        · exact ⟨kept_append_addressed_pull kept (open_resolution_kept before) (open_resolution_kept after),
            prior ++ pulled report, by simpa only [project_append, project_addressedReportEvents] using after⟩
        · intro event member t ht
          rcases List.mem_cons.mp member with old | later
          · cases old
            cases ht
          · rw [settle_clock_eq kept.allowed.2]
            exact settle_at_map_base timed event later t ht
        · rw [settle_clock_eq kept.allowed.2]
          intro recover
          have ok' := settleFlushTimeOk_addressedReportEvents kept.allowed.2 report es
          rw [settle_recoverable_iff ok', project_append, project_addressedReportEvents]
          exact deadline ((settle_recoverable_iff kept.allowed.2 _).mp recover)
  · intro s log h now rel
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨p, s', es, hrun, baseAfter, hat, hon, href⟩ := base.pull now baseRel
    have afterRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s'
        (log ++ es.map TcpSettleEv.base) (h ++ pulled p) := by
      simpa only [liftEv_pulled] using step_base hk baseRel baseAfter
    refine ⟨p, s', es.map TcpSettleEv.base, hrun, afterRel, ?_, ?_, ?_⟩
    · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
    · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
    · intro x hp why hback
      subst p
      obtain ⟨s'', es', hrun', baseAfter', hat', hon'⟩ := href x rfl why hback
      have baseAfter1 : OpenResolutionRel mem laws config key cookieKey deviceMtu s''
          (project (log ++ es.map TcpSettleEv.base) ++ es')
          ((hBase ++ pulled (.Up x)) ++ [.above (.refusal why)]) := by
        simpa only [project_append, project_map_base, pulled, List.append_assoc,
          List.singleton_append] using baseAfter'
      have baseMid : OpenResolutionRel mem laws config key cookieKey deviceMtu s'
          (project (log ++ es.map TcpSettleEv.base)) (hBase ++ pulled (.Up x)) := by
        simpa only [project_append, project_map_base] using baseAfter
      have nextRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s''
          (log ++ es.map TcpSettleEv.base ++ es'.map TcpSettleEv.base)
          (h ++ [.up (.record x), .above (.refusal why)]) := by
        simpa only [pulled, liftEv, liftAsked, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] using step_base afterRel.1 baseMid baseAfter1
      have hok' := afterRel.1.allowed.2
      refine ⟨s'', es'.map TcpSettleEv.base, hrun', nextRel, ?_, ?_⟩
      · rw [settle_clock_eq hok', project_append, project_map_base]
        exact settle_at_map_base hat'
      · rw [settle_clock_eq hok']
        have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey)
            (project (log ++ es.map TcpSettleEv.base)) es'
            ((openResolutionForm config deviceMtu key cookieKey).clock
              (project (log ++ es.map TcpSettleEv.base)) now)
            ((openResolutionForm config deviceMtu key cookieKey).clock
              (project (log ++ es.map TcpSettleEv.base)) now) := by
          simpa only [project_append, project_map_base] using hon'
        exact settle_onTime_of_base hok' hon1
  · intro s log h rq _
    cases rq
  · intro s log h now rq _
    cases rq
  · intro s log h now rel
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨o, prepared, es, hread, basePrep, hat, hsend, hquiet⟩ := base.prepare now baseRel
    have prepRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu prepared
        (log ++ es.map TcpSettleEv.base) h := by
      have h0 := step_base hk baseRel (xs := []) (by simpa only [List.append_nil] using basePrep)
      simpa only [List.map_nil, List.append_nil] using h0
    have basePrepProj : OpenResolutionRel mem laws config key cookieKey deviceMtu prepared
        (project (log ++ es.map TcpSettleEv.base)) hBase := by
      simpa only [project_append, project_map_base] using basePrep
    have hok' := prepRel.1.allowed.2
    refine ⟨o, prepared, es.map TcpSettleEv.base, hread, prepRel, ?_, ?_, ?_⟩
    · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
    · intro hd ho
      subst o
      obtain ⟨hbound, hsized, hon, hemit, hunsent, hdef⟩ := hsend hd rfl
      refine ⟨hbound, hsized, ?_, ?_, ?_, ?_⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
      · intro out hlen
        obtain ⟨s'', out', es', hrun, hlen', baseAfter, hat', hon'⟩ := hemit out hlen
        have baseAfterProj : OpenResolutionRel mem laws config key cookieKey deviceMtu s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.down (.unit hd.requested out'.val)]) := by
          simpa only [project_append, project_map_base] using baseAfter
        refine ⟨s'', out', es'.map TcpSettleEv.base, hrun, hlen',
          step_base prepRel.1 basePrepProj baseAfterProj, ?_, ?_⟩
        · rw [settle_clock_eq hok', project_append, project_map_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey)
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm config deviceMtu key cookieKey).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm config deviceMtu key cookieKey).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base] using hon'
          exact settle_onTime_of_base hok' hon1
      · intro f
        obtain ⟨s'', es', hrun, baseAfter, hat', hon'⟩ := hunsent f
        have baseAfterProj : OpenResolutionRel mem laws config key cookieKey deviceMtu s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.down (.request hd.requested), .unsent f]) := by
          simpa only [project_append, project_map_base] using baseAfter
        refine ⟨s'', es'.map TcpSettleEv.base, hrun,
          step_base prepRel.1 basePrepProj baseAfterProj, ?_, ?_⟩
        · rw [settle_clock_eq hok', project_append, project_map_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey)
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm config deviceMtu key cookieKey).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm config deviceMtu key cookieKey).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base] using hon'
          exact settle_onTime_of_base hok' hon1
      · obtain ⟨s'', es', hrun, ⟨baseAfter, hdefers⟩, hat', hon'⟩ := hdef
        have baseAfterProj : OpenResolutionRel mem laws config key cookieKey deviceMtu s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.deferred (callTime now)]) := by
          simpa only [project_append, project_map_base] using baseAfter
        refine ⟨s'', es'.map TcpSettleEv.base, hrun,
          ⟨step_base prepRel.1 basePrepProj baseAfterProj, ?_⟩, ?_, ?_⟩
        · rcases hdefers with hnone | ⟨d, rfl, hdefD, htimeD, hwaitsD⟩
          · exact Or.inl fun e he => by
              obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
              exact hnone e₀ he₀
          · refine Or.inr ⟨.base d, rfl, hdefD, ?_, ?_⟩
            · rw [settle_clock_eq hok', project_append, project_map_base]
              exact htimeD
            · intro e hw
              cases e with
              | base e₀ => exact settle_asks_base (hwaitsD e₀ hw)
              | settleNoop _ | settleClean _ | settleFlush _ _ _ | pullReport _ => cases hw
        · rw [settle_clock_eq hok', project_append, project_map_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey)
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm config deviceMtu key cookieKey).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm config deviceMtu key cookieKey).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base] using hon'
          exact settle_onTime_of_base hok' hon1
    · intro ho
      subst o
      obtain ⟨hon, hdone⟩ := hquiet rfl
      refine ⟨?_, fun hnothing => ?_⟩
      · rw [settle_clock_eq hk.allowed.2]
        exact settle_onTime_of_base hk.allowed.2 hon
      · obtain ⟨hdue, hfin⟩ := hdone hnothing
        refine ⟨fun w hw hlt => ?_, fun w hw hmax hrec => ?_⟩
        · rw [settle_clock_eq hk.allowed.2] at hlt ⊢
          rw [settle_due_iff, project_append, project_map_base]
          exact hdue w hw hlt
        · rw [settle_latest_eq hok', settle_recoverable_iff hok',
            project_append, project_map_base] at hrec
          have hfinBase := hfin w hw hmax hrec
          change (openResolutionFormWithSettle config deviceMtu key cookieKey).Finished
            (log ++ es.map TcpSettleEv.base)
          rw [settle_finished_iff, project_append, project_map_base]
          exact ⟨hfinBase, hok'⟩
  · intro s log h rel
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨s', hrun, baseAfter⟩ := base.unblocked baseRel
    exact ⟨s', hrun, hk, hBase, baseAfter⟩
  · intro s log h rel
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨w, hrun, hdead⟩ := base.wake baseRel
    refine ⟨w, hrun, fun hrec t hmiss => ?_⟩
    rw [settle_latest_eq hk.allowed.2, settle_recoverable_iff hk.allowed.2] at hrec
    exact hdead hrec t (fun hrecT => hmiss ((settle_recoverable_iff hk.allowed.2 t).mpr hrecT))
  · obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ := base.progress
    exact ⟨rank, burst,
      fun now s' rel => taken now s' rel.2.choose_spec,
      fun now s' rel => empty now s' rel.2.choose_spec,
      fun now s' rel => prepare now s' rel.2.choose_spec,
      fun now s' s'' w rel hp hpull hw hne hlt => by
        obtain ⟨hk, hBase, baseRel⟩ := rel
        rw [settle_clock_eq hk.allowed.2] at hlt ⊢
        exact poll now s' s'' w baseRel hp hpull hw hne hlt,
      fun now hd s' out s'' out' rel => emit now hd s' out s'' out' rel.2.choose_spec,
      fun now hd s' f s'' rel => unsent now hd s' f s'' rel.2.choose_spec⟩

/-- Resolution failure (`failed_v6`) preserves `OpenResolutionRelWithSettle`. -/
theorem tcp_resolution_failed_with_settle {s : Tcp M Bf Rn Rw Ow} {h : List LayerEvSettle}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (related : ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next log
        (h ++ [.failed token.val]) := by
  obtain ⟨log, hk, hBase, baseRel⟩ := related
  obtain ⟨topInv, waits, trace, agrees, accounted⟩ := baseRel
  obtain ⟨next, names, run, kept, nextTrace, crossing, written⟩ :=
    failed_v6_keeps_open now token nonzero topInv trace agrees accounted
  have baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu next
      (project log ++ [.resolution (.failed token.val names)]) (hBase ++ [.failed token.val]) :=
    ⟨kept, _, nextTrace, crossing, written⟩
  exact ⟨next, run, log ++ [.base (.resolution (.failed token.val names))],
    step_base hk ⟨topInv, waits, trace, agrees, accounted⟩ baseAfter⟩

/-- Resolution waiting (`waiting_for_v6` followed by `deferred`) preserves
`OpenResolutionRelWithSettle`. -/
theorem tcp_resolution_waiting_with_settle
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEvSettle} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U64) (nonzero : token ≠ 0#u64)
    (before : ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu offered log h) :
    ∃ marked next, (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next log
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨priorLog, _, _, priorBase⟩ := before
  obtain ⟨log, hk, hBase, readyBase⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, _, kept, _, _⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero
      ⟨project priorLog, priorBase.1⟩ prepared readyBase
  have baseAfter : OpenResolutionRel mem laws config key cookieKey deviceMtu next
      (project log ++ (events ++ [.resolution (.waiting token.val record)]))
      (hBase ++ [.waiting token.val, .deferred (callTime now)]) := by
    simpa only [List.append_assoc] using kept
  exact ⟨marked, next, waitRun, deferRun,
    log ++ (events ++ [CallsEv.resolution (.waiting token.val record)]).map TcpSettleEv.base,
    step_base hk readyBase baseAfter⟩

#print axioms OpenResolutionRelWithSettle.start
#print axioms OpenResolutionRelWithSettle.with_too_big
#print axioms tcp_settle_keeps_open_resolution
#print axioms tcp_meets_open_resolution_with_settle
#print axioms tcp_resolution_failed_with_settle
#print axioms tcp_resolution_waiting_with_settle

end TcpLayerTopJoin
