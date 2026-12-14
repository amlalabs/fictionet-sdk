import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Top.Join.ResolutionFailed
import TcpLayer.Top.Join.ResolutionRecoverable
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import LayerOnTime

/-! The open-API TCP relation across an IPv6 resolution failure. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private def resolutionInput : CallsBelow Msg → Option ResolutionInput
  | .resolution input => some input
  | _ => none

def crossedResolution : LayerEv → Option ResolutionInput
  | .waiting token => some (.waiting token)
  | .failed token => some (.failed token)
  | _ => none

/-- The lower layer sees the order of waits and failures. Only TCP reads
the record IDs carried by its call log. -/
def ResolutionHistoryAgrees (history : List ResolutionEvent) (crossed : List LayerEv) : Prop :=
  history.map ResolutionEvent.input = crossed.filterMap crossedResolution

private theorem resolutionInputs_log (log : List (CallsEv Msg)) :
    (log.flatMap CallsEv.below).filterMap resolutionInput = (resolutions log).map ResolutionEvent.input := by
  have plainHost (input : TcpProtoSpec.HostForm.Below Msg) :
      resolutionInput (hostBelowToCalls input) = none := by
    unfold hostBelowToCalls
    split <;> rfl
  have plainRefusal (reason : IpRefusal) : resolutionInput reason.below = none :=
    by cases reason <;> rfl
  induction log with
  | nil => rfl
  | cons e rest ih =>
    have head : e.below.filterMap resolutionInput = (resolutions [e]).map ResolutionEvent.input := by
      cases e with
      | host _ => simp [CallsEv.below, resolutions, List.filterMap_map, plainHost]
      | unsentReply _ _ _ _ _ | unsentConnReply _ _ _ _ _ _ | unsentSeg _ _ _ _ _ =>
        simp [CallsEv.below, resolutions, plainRefusal]
      | _ => simp [CallsEv.below, resolutions, resolutionInput]
    change (([e] ++ rest).flatMap CallsEv.below).filterMap resolutionInput =
      (resolutions ([e] ++ rest)).map ResolutionEvent.input
    rw [List.flatMap_append, List.filterMap_append, ih, resolutions_append, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, head]

private theorem resolutionInputs_crossed (done h : List LayerEv) :
    (tookBelow tcpReading done h).filterMap resolutionInput = h.filterMap crossedResolution := by
  induction h generalizing done with
  | nil => rfl
  | cons e rest ih =>
    have head : (tookBelow tcpReading done [e]).filterMap resolutionInput = [e].filterMap crossedResolution := by
      cases e with
      | below b =>
        cases b with
        | Upward p => cases p <;> rfl
        | ProbeDue _ _ => rfl
      | unsent f =>
        have plain : resolutionInput (tcpRefusalOf f).below = none := by cases tcpRefusalOf f <;> rfl
        change [((tcpRefusalOf f).below : CallsBelow Msg)].filterMap resolutionInput = []
        rw [List.filterMap_cons, plain]
        rfl
      | _ => rfl
    change (tookBelow tcpReading done ([e] ++ rest)).filterMap resolutionInput =
      ([e] ++ rest).filterMap crossedResolution
    rw [tookBelow_append, List.filterMap_append, ih, List.filterMap_append, head]

theorem ResolutionHistoryAgrees.of_kept
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    ResolutionHistoryAgrees (resolutions log) h := by
  have crossing := congrArg (List.filterMap resolutionInput) related.kept.below
  exact (resolutionInputs_log log).symm.trans (crossing.trans (resolutionInputs_crossed [] h))

/-- Ordinary calls cannot append a resolution operation unless one
crossed from the lower layer. -/
theorem resolutions_of_ordinary
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h crossed : List LayerEv}
    (before : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (quiet : crossed.filterMap crossedResolution = []) :
    resolutions es = [] := by
  have old := ResolutionHistoryAgrees.of_kept before
  have current := ResolutionHistoryAgrees.of_kept after
  unfold ResolutionHistoryAgrees at old current
  rw [resolutions_append, List.map_append, List.filterMap_append, quiet, ← old] at current
  exact List.map_eq_nil_iff.mp (List.append_cancel_left current)

def WaitersAccounted (s : Tcp M Bf Rn Rw Ow) (waits : Nat → Option Nat) : Prop :=
  ∀ i row, SlotSome mem s i row → row.incarnation.wait_v6 ≠ 0#u64 →
    waits (slotRecordId i row) = some row.incarnation.wait_v6.val

theorem WaitersAccounted.empty {s : Tcp M Bf Rn Rw Ow}
    (clear : ∀ i row, SlotSome mem s i row → row.incarnation.wait_v6 = 0#u64) :
    WaitersAccounted (mem := mem) s (fun _ => none) :=
  fun i row slot marked => (marked (clear i row slot)).elim

theorem WaitersAccounted.of_same_rows {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat} (same : after.rows = before.rows)
    (accounted : WaitersAccounted (mem := mem) before waits) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  apply accounted i row _ marked
  simpa only [SlotSome, same] using present

/-- A delivered failure is a local TCP input. Reports are pulled separately. -/
theorem kept_resolution_failed {Secret : Type} {cfgOf : Secret → TcpProtoSpec.LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : TcpProtoSpec.EndpointConfig}
    {cookies : Option TcpProtoSpec.Cookie.Tag} {log : List (CallsEv Msg)} {h : List LayerEv}
    {token : Nat} {names : List Nat}
    (kept : Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg cookies) tcpReading log h) :
    Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg cookies) tcpReading
      (log ++ [.resolution (.failed token names)]) (h ++ [.failed token]) := by
  refine ⟨allowed_resolution_snoc _ kept.allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, tookBelow_append, kept.below]
    rfl
  · rw [List.flatMap_append, tookAbove_append, kept.above]
    simp [TcpProtoSpec.HostCalls.form, CallsEv.above, tookAbove]
  · simpa [ups_append, Rfc.madeUp, List.flatMap_append, TcpProtoSpec.HostCalls.form, CallsEv.up] using kept.up
  · simpa [downs_append, Rfc.madeDown, List.flatMap_append, TcpProtoSpec.HostCalls.form, CallsEv.down] using kept.down

/-- The native failure can extend the trace with the reported record
names, then consume the delivered token without losing the origin of
any remaining marker. -/
theorem failed_v6_extends_resolution_trace
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {history : List ResolutionEvent} {h : List LayerEv} {waits : Nat → Option Nat} {count : Usize}
    (now token : U64) (nonzero : token ≠ 0#u64)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (queue : HostQueueInv mem laws s log)
    (trace : ResolutionTrace history waits) (agrees : ResolutionHistoryAgrees history h)
    (accounted : WaitersAccounted (mem := mem) s waits) :
    ∃ next pending names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      pendingReports log = some pending ∧
      HostQueueInv mem laws next (log ++ [.resolution (.failed token.val names)]) ∧
      ResolutionTrace (history ++ [.failed token.val names])
        (resolutionWaitStep waits (.failed token.val names)) ∧
      ResolutionHistoryAgrees (history ++ [.failed token.val names]) (h ++ [.failed token.val]) ∧
      WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.failed token.val names)) ∧
      let reports := recordResolutionReports pending names
      reports.Nodup ∧
      (∀ i row, SlotSome mem next i row →
        (row.reports.pending = true ↔ rowPendingReports row ≠ [])) ∧
      ∀ nm report, (nm, report) ∈ reports ↔
        ∃ i row, SlotSome mem next i row ∧ slotRecordId i row = nm ∧ report ∈ rowPendingReports row := by
  obtain ⟨next, pending, names, run, slots, old, distinct, matched, noDup, flags, members, keepQueue⟩ :=
    failed_v6_report_callback now token countRead queue
  have nonzeroVal : token.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
  have valid : (ResolutionEvent.failed token.val names).valid waits := by
    refine ⟨nonzeroVal, distinct, fun nm listed => ?_⟩
    obtain ⟨i, row, seen, id, marker, _⟩ := (matched nm).mp listed
    rw [← id, ← marker]
    exact accounted i row seen (fun zero => nonzero (marker.symm.trans zero))
  have crossed : ResolutionHistoryAgrees (history ++ [.failed token.val names]) (h ++ [.failed token.val]) := by
    unfold ResolutionHistoryAgrees at agrees ⊢
    simp [ResolutionEvent.input, crossedResolution, agrees]
  have queueAfter := keepQueue (log ++ [.resolution (.failed token.val names)])
    (by unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty log <;> rfl)
    (fun _ _ member => List.mem_append_left _ member)
    (pendingReports_resolution_failed log token.val names pending old)
  refine ⟨next, pending, names, run, old, queueAfter, trace.snoc valid, crossed, ?_, noDup, flags, members⟩
  intro i row present marked
  obtain ⟨prior, seen, rfl⟩ := (slots i row).mp present
  by_cases matched : prior.incarnation.wait_v6 = token
  · simp [TcpEffect.failIfWaiting, matched, TcpEffect.failedResolutionRow] at marked
  · have priorMarked : prior.incarnation.wait_v6 ≠ 0#u64 := by
      simpa [TcpEffect.failIfWaiting, matched] using marked
    have current := accounted i prior seen priorMarked
    have different : prior.incarnation.wait_v6.val ≠ token.val :=
      fun eq => matched (UScalar.eq_of_val_eq eq)
    simp [TcpEffect.failIfWaiting, matched, resolutionWaitStep, current, different]

/-- Keep the open-API TCP relation when the lower layer delivers the actual
resolution failure. Its local log records the reports before a later pull. -/
theorem failed_v6_keeps_open
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    {waits : Nat → Option Nat} (now token : U64) (nonzero : token ≠ 0#u64)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (trace : ResolutionTrace (resolutions log) waits)
    (agrees : ResolutionHistoryAgrees (resolutions log) h)
    (accounted : WaitersAccounted (mem := mem) s waits) :
    ∃ next names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      let after := log ++ [.resolution (.failed token.val names)]
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next after (h ++ [.failed token.val]) ∧
      ResolutionTrace (resolutions after) (resolutionWaitStep waits (.failed token.val names)) ∧
      ResolutionHistoryAgrees (resolutions after) (h ++ [.failed token.val]) ∧
      WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.failed token.val names)) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  obtain ⟨cs, reads, rows, notBefore, due⟩ := related.witness
  obtain ⟨count, countRead, _⟩ := rows.1.count_ok
  obtain ⟨next, _, names, run, _, queue, traceAfter, agreesAfter, stillAccounted, _⟩ :=
    failed_v6_extends_resolution_trace now token nonzero countRead related.host_queue trace agrees accounted
  obtain ⟨native, result, shaped, countAfter, _, reported⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows s now token countRead
  have sameResult : next = native := Library.ok_inj (run.symm.trans result)
  subst native
  have sameCount := countAfter.trans countRead.symm
  have slots := failed_slots laws.rows sameCount reported
  have sameClock : next.clock = s.clock := by
    have projected := congrArg (fun (state : Tcp M Bf Rn Rw Ow) => state.clock) shaped
    exact projected
  have sameGen : next.generation = s.generation := by
    have projected := congrArg (fun (state : Tcp M Bf Rn Rw Ow) => state.generation) shaped
    exact projected
  have rowsAfter := failed_rows rows.1 sameCount sameGen slots
  have recordsAfter := failed_records rows.2 slots
  obtain ⟨notBeforeAfter, dueAfter⟩ := failed_deadlines notBefore due sameClock slots
  have clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu next log := by
    have write := failed_clock related.clock_inv (reports := next.reports_owed) sameCount
      (by simpa only [← shaped] using slots)
    simpa only [← shaped] using write
  let event : CallsEv Msg := .resolution (.failed token.val names)
  let after := log ++ [event]
  have sameHost : toHostLog after = toHostLog log := by
    rw [toHostLog_append]
    exact List.append_nil _
  have sameLatest : r.latest after = r.latest log := by
    dsimp only [after, r]
    rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
    exact Nat.max_zero _
  have sameOwed : owedState after = owedState log := by
    unfold owedState after
    rw [owedFrom_append]
    cases owedFrom OwedState.empty log <;> rfl
  have keepsDeferred (t nm : Nat) (present : CallsEv.deferred t nm ∈ log) :
      CallsEv.deferred t nm ∈ after :=
    List.mem_append_left _ present
  have kept : Kept r tcpReading after (h ++ [.failed token.val]) :=
    kept_resolution_failed related.kept
  have clockAfter : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu next after :=
    { clock with
      non_decreasing := kept.allowed.2.2.2.1
      clock_eq := clock.clock_eq.trans sameLatest.symm
      host_time_le := by rw [sameHost]; exact clock.host_time_le }
  have recBack (recover : r.Recoverable after (r.latest after)) : r.Recoverable log (r.latest log) := by
    rw [sameLatest] at recover
    exact recoverable_of_report_queue related.kept.allowed (Nat.le_refl _) sameHost.symm sameOwed.symm
      (fun t nm seen => by
        rcases List.mem_append.mp seen with known | impossible
        · exact known
        · have bad : CallsEv.deferred t nm = CallsEv.resolution (.failed token.val names) :=
            List.mem_singleton.mp impossible
          cases bad)
      recover
  have witness := TcpLayerTopRowsInvPlusHost.rowsWitnessAt_of_same_rows_same_hostLog
    (s := next) (s' := next) (cs := cs) ⟨reads, ⟨rowsAfter, recordsAfter⟩, notBeforeAfter, dueAfter⟩
    rfl (fun _ _ => Iff.rfl) sameHost (Nat.le_refl _) keepsDeferred recBack
  refine ⟨next, names, run, ?_, ?_, ?_, stillAccounted⟩
  · exact ⟨kept, clockAfter, queue, ⟨cs, witness⟩, sameHost.symm ▸ related.no_wire_close,
      sameHost.symm ▸ related.no_rtt_cleared, sameHost.symm ▸ related.open_first⟩
  · rw [resolutions_append]; exact traceAfter
  · rw [resolutions_append]; exact agreesAfter

/-- The open TCP call relation carries the native waiter markers and the
RFC trace that authorizes reports for those markers. -/
def OpenResolutionRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h ∧
    ∃ waits, ResolutionTrace (resolutions log) waits ∧ ResolutionHistoryAgrees (resolutions log) h ∧
      WaitersAccounted (mem := mem) s waits

noncomputable def openResolutionForm (config : memory.Config) (deviceMtu : U32)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) :=
  formWithResolution Msg (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (tcpCookieTags cookieKey)

theorem open_resolution_kept
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : OpenResolutionRel mem laws config key cookieKey deviceMtu s log h) :
    Kept (openResolutionForm config deviceMtu key cookieKey) tcpReading log h := by
  obtain ⟨base, waits, trace, _, _⟩ := related
  exact ⟨⟨base.kept.allowed, waits, trace⟩, base.kept.below, base.kept.above, base.kept.up, base.kept.down⟩

theorem OpenResolutionRel.of_ordinary
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h crossed : List LayerEv}
    (before : OpenResolutionRel mem laws config key cookieKey deviceMtu s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (quiet : crossed.filterMap crossedResolution = [])
    (preserves : ∀ {waits}, WaitersAccounted (mem := mem) s waits →
      WaitersAccounted (mem := mem) next waits) :
    OpenResolutionRel mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed) := by
  obtain ⟨base, waits, trace, _, accounted⟩ := before
  have noResolution := resolutions_of_ordinary base after quiet
  refine ⟨after, waits, ?_, ResolutionHistoryAgrees.of_kept after, preserves accounted⟩
  simpa only [resolutions_append, noResolution, List.append_nil] using trace

theorem OpenResolutionRel.onTime
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h : List LayerEv} {t t' : Nat}
    (after : OpenResolutionRel mem laws config key cookieKey deviceMtu s (log ++ es) h)
    (before : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      log es t t') :
    OnTime (openResolutionForm config deviceMtu key cookieKey) log es t t' := by
  obtain ⟨_, waits, trace, _, _⟩ := after
  rintro ⟨suffix, own, fromNow, finished, _⟩
  exact recoverable_with_resolution trace (before ⟨suffix, own, fromNow, finished⟩)

/-- The local failure records an untimed event and keeps the TCP log
finishable at the same call. -/
theorem tcp_resolution_failed_within
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {g : List (CallsEv Msg)} {T : U64}
    {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv}
    (token : U64) (nonzero : token ≠ 0#u64)
    (related : Within (OpenResolutionRel mem laws config key cookieKey deviceMtu)
      (openResolutionForm config deviceMtu key cookieKey) g T s h) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s T token = ok next ∧
      Within (OpenResolutionRel mem laws config key cookieKey deviceMtu)
        (openResolutionForm config deviceMtu key cookieKey) g T next (h ++ [.failed token.val]) := by
  obtain ⟨log, ⟨base, waits, trace, agrees, accounted⟩, stamped⟩ := related
  obtain ⟨next, names, run, kept, afterTrace, crossed, native⟩ :=
    failed_v6_keeps_open T token nonzero base trace agrees accounted
  let event : CallsEv Msg := .resolution (.failed token.val names)
  let after := log ++ [event]
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let time := (openResolutionForm config deviceMtu key cookieKey).clock log T
  have sameTime : time = r.clock log T := resolution_clock log T
  have sameHost : toHostLog after = toHostLog log := by
    rw [toHostLog_append]
    exact List.append_nil _
  have sameOwed : owedState after = owedState log := by
    unfold owedState after
    rw [owedFrom_append]
    cases owedFrom OwedState.empty log <;> rfl
  have latest : r.latest after = r.latest log := by
    dsimp only [r, after]
    rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
    exact Nat.max_zero _
  refine ⟨next, run, Within.grow (es := [event]) stamped
    ⟨kept, _, afterTrace, crossed, native⟩ (fun _ member _ timed => ?_) ?_⟩
  · obtain rfl := List.mem_singleton.mp member
    cases timed
  · rintro ⟨suffix, own, fromNow, finished, _⟩
    have canFinish : r.Recoverable log time := ⟨suffix, own, fromNow, finished⟩
    have atTime : r.latest after ≤ time := by
      rw [latest, sameTime]
      exact Nat.le_max_right _ _
    have afterFinish := recoverable_of_report_queue kept.kept.allowed atTime sameHost sameOwed
      (fun _ _ => List.mem_append_left _) canFinish
    exact recoverable_with_resolution afterTrace afterFinish

#print axioms tcp_resolution_failed_within
#print axioms failed_v6_keeps_open

#print axioms failed_v6_extends_resolution_trace

end TcpLayerTopJoin
