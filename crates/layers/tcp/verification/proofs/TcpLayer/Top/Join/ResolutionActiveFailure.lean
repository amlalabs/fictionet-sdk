import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Lemmas.NoHangs.Fixed.Resolution
import TcpLayer.Lemmas.NoHangs.Fixed.Silent
import TcpLayer.Lemmas.Refusals.Finish
import TcpLayer.Lemmas.ResolutionOnTime
import TcpLayer.Lemmas.Sack.SkipsReported
import TcpLayer.Lemmas.Timers.RowUnsent.LossesDue
import TcpLayer.Top.Join.ResetsLead
import TcpLayer.Top.Join.ResolutionFailed
import TcpLayer.Top.Join.RowsKeptResolution
import TcpLayer.Top.Join.StrictForm
import TcpLayer.Top.Join.Waiters
import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Top.Join.ResolutionRecoverable
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import LayerOnTime
import TcpLayer.Inv.OrphansShut

/-! The open-API TCP relation across an IPv6 resolution failure. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls
open TcpLayerTopTimersRowUnsentCond (LossDue LossesDue)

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
      | unsentReply _ _ _ _ _ _ | unsentConnReply _ _ _ _ _ _ | unsentSeg _ _ _ _ _ _ =>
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
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h) :
    ResolutionHistoryAgrees (resolutions log) h := by
  have crossing := congrArg (List.filterMap resolutionInput) related.kept.below
  exact (resolutionInputs_log log).symm.trans (crossing.trans (resolutionInputs_crossed [] h))

/-- Ordinary calls cannot append a resolution operation unless one
crossed from the lower layer. -/
theorem resolutions_of_ordinary
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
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

variable {settled : Nat → Nat → Prop}

/-- A delivered failure is a local TCP input. Reports are pulled separately. -/
theorem kept_resolution_failed {Secret : Type} {cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : TcpProtoSpec.EndpointConfig}
    {cookies : Option TcpProtoSpec.Cookie.Tag} {log : List (CallsEv Msg)} {h : List LayerEv}
    {token : Nat} {names : List Nat}
    (kept : Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled) tcpReading log h) :
    Kept (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg cookies settled) tcpReading
      (log ++ [.resolution (.failed token names)]) (h ++ [.failed token]) := by
  refine ⟨allowed_resolution_snoc _ kept.allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, tookBelow_append, kept.below]
    rfl
  · rw [List.flatMap_append, tookAbove_append, kept.above]
    simp [TcpProtoSpec.HostCalls.form, CallsEv.above, tookAbove]
  · simpa [ups_append, Rfc.madeUp, List.flatMap_append, TcpProtoSpec.HostCalls.form, CallsEv.up] using kept.up
  · simpa [downs_append, Rfc.madeDown, List.flatMap_append, TcpProtoSpec.HostCalls.form, CallsEv.down] using kept.down

/-- `names` are the connections whose row waits for `token` and has its reports on. -/
def ToldFrom (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (token : U128)
    (names : List Nat) : Prop :=
  ∀ nm, nm ∈ names ↔ ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧
    row.incarnation.wait_v6 = token ∧ row.settings.reports = .On

/-- The native failure can extend the trace with the reported record
names, then consume the delivered token without losing the origin of
any remaining marker. -/
theorem failed_v6_extends_resolution_trace
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    {history : List ResolutionEvent} {h : List LayerEv} {waits : Nat → Option Nat} {count : Usize}
    (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (queue : HostQueueInv mem laws s log)
    (trace : ResolutionTrace history waits) (agrees : ResolutionHistoryAgrees history h)
    (accounted : WaitersAccounted (mem := mem) s waits) :
    ∃ next pending names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ToldFrom mem s token names ∧ pendingReports log = some pending ∧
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
    failed_v6_report_callback now token nonzero countRead queue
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
  refine ⟨next, pending, names, run, matched, old, queueAfter, trace.snoc valid, crossed, ?_, noDup, flags, members⟩
  intro i row present marked
  obtain ⟨prior, seen, rfl⟩ := (slots i row).mp present
  by_cases matched : prior.incarnation.wait_v6 = token
  · simp [TcpEffect.failIfWaiting, matched, TcpEffect.failedResolutionRow] at marked
  · have priorMarked : prior.incarnation.wait_v6 ≠ 0#u128 := by
      simpa [TcpEffect.failIfWaiting, matched] using marked
    have current := accounted i prior seen priorMarked
    have different : prior.incarnation.wait_v6.val ≠ token.val :=
      fun eq => matched (UScalar.eq_of_val_eq eq)
    simp [TcpEffect.failIfWaiting, matched, resolutionWaitStep, current, different]

/-- Keep the open-API TCP relation when the lower layer delivers the actual
resolution failure. Its local log records the reports before a later pull. -/
theorem failed_v6_keeps_open
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    {waits : Nat → Option Nat} (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (trace : ResolutionTrace (resolutions log) waits)
    (agrees : ResolutionHistoryAgrees (resolutions log) h)
    (accounted : WaitersAccounted (mem := mem) s waits) :
    ∃ next names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧ ToldFrom mem s token names ∧
      let after := log ++ [.resolution (.failed token.val names)]
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next after (h ++ [.failed token.val]) ∧
      ResolutionTrace (resolutions after) (resolutionWaitStep waits (.failed token.val names)) ∧
      ResolutionHistoryAgrees (resolutions after) (h ++ [.failed token.val]) ∧
      WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.failed token.val names)) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  obtain ⟨cs, reads, rows, notBefore, due⟩ := related.witness
  obtain ⟨count, countRead, _⟩ := rows.1.count_ok
  obtain ⟨next, _, names, run, told, _, queue, traceAfter, agreesAfter, stillAccounted, _⟩ :=
    failed_v6_extends_resolution_trace now token nonzero countRead related.host_queue trace agrees accounted
  obtain ⟨native, result, shaped, countAfter, _, reported⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows s now nonzero countRead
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
  have clock : ClockInv mem laws config key cookieKey deviceMtu next log := by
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
  have clockAfter : ClockInv mem laws config key cookieKey deviceMtu next after :=
    clock.frame [.log] (by clock_same) <| by
      clock_rest
      case non_decreasing => exact kept.allowed.2.2.2.1
      case clock_eq => exact clock.clock_eq.trans sameLatest.symm
      case host_time_le => rw [sameHost]; exact clock.host_time_le
  have recBack (recover : r.Recoverable after (r.latest after)) : r.Recoverable log (r.latest log) := by
    rw [sameLatest] at recover
    exact recoverable_of_report_queue related.kept.allowed (Nat.le_refl _) sameHost.symm sameOwed.symm
      (fun t nm seen => by
        rcases List.mem_append.mp seen with known | impossible
        · exact known
        · have bad : CallsEv.deferred t nm = CallsEv.resolution (.failed token.val names) :=
            List.mem_singleton.mp impossible
          cases bad)
      (fun _ runs => runs.of_prefix) recover
  have witness := TcpLayerTopRowsInvPlusHost.rowsWitnessAt_of_same_rows_same_hostLog
    (s := next) (s' := next) (cs := cs) ⟨reads, ⟨rowsAfter, recordsAfter⟩, notBeforeAfter, dueAfter⟩
    rfl (fun _ _ => Iff.rfl) sameHost (Nat.le_refl _) keepsDeferred recBack rowsAfter.timers_kept.append
  refine ⟨next, names, run, told, ?_, ?_, ?_, stillAccounted⟩
  · exact ⟨kept, clockAfter, queue, ⟨cs, witness⟩, sameHost.symm ▸ related.only_logged, sameHost.symm ▸ related.opened⟩
  · rw [resolutions_append]; exact traceAfter
  · rw [resolutions_append]; exact agreesAfter

/-- The open TCP relation over names settled as `settled` says: the host's invariant, the names
it gave (`NamesOk`), each native resolution marker beside a local RFC trace that authorizes
reports for those markers, the marker of every connection that waits by the log
(`WaitersHeld`), what each lost segment was refused for (`LossesDue`), and that no text that the
peer reported was sent again (`SkipsReported`). -/
def OpenResolutionRelOf (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (settled : Nat → Nat → Prop)
    (s : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h ∧ NamesOk mem settled s log ∧
    ∃ waits, ResolutionTrace (resolutions log) waits ∧ ResolutionHistoryAgrees (resolutions log) h ∧
      WaitersAccounted (mem := mem) s waits ∧ WaitersHeld mem s log ∧ LossesDue log ∧
      SkipsReported config key cookieKey deviceMtu log ∧ ResetsLead mem s log

/-- The open TCP relation of a host that no row settled of: no name is settled. -/
abbrev OpenResolutionRel (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop :=
  OpenResolutionRelOf mem laws config key cookieKey deviceMtu fun _ _ => False

noncomputable def openResolutionForm (config : TcpHostConfig) (deviceMtu : U32)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (settled : Nat → Nat → Prop := fun _ _ => False) :=
  formWithResolution Msg (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    config.runs (tcpCookieTags cookieKey) settled

section

variable {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)} {h crossed : List LayerEv}

theorem OpenResolutionRelOf.named
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h) :
    WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s log h :=
  have ⟨base, names, _, _, _, _, _, _, _, leads⟩ := related
  ⟨base, names, leads.free⟩

theorem open_resolution_kept
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h) :
    Kept (openResolutionForm config deviceMtu key cookieKey settled) tcpReading log h := by
  obtain ⟨base, named, waits, trace, _, _, _, _, skips, -⟩ := related
  have kept := kept_strict base.kept named.refused
  exact ⟨⟨kept.allowed, ⟨waits, trace⟩, skips⟩, kept.below, kept.above, kept.up, kept.down⟩

theorem OpenResolutionRelOf.of_ordinary
    (before : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (names : NamesOk mem settled next (log ++ es))
    (quiet : crossed.filterMap crossedResolution = [])
    (preserves : ∀ {waits}, WaitersAccounted (mem := mem) s waits →
      WaitersAccounted (mem := mem) next waits)
    (waiting : WaitersHeld mem s log → (∀ token nm, .resolution (.waiting token (some nm)) ∉ es) →
      WaitersHeld mem next (log ++ es))
    (due : LossesDue es) (skips : SkipsReported config key cookieKey deviceMtu (log ++ es))
    (leads : ResetsLead mem next (log ++ es)) :
    OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next (log ++ es) (h ++ crossed) := by
  obtain ⟨base, _, waits, trace, _, accounted, held, lost, _⟩ := before
  have noResolution := resolutions_of_ordinary base after quiet
  refine ⟨after, names, waits, ?_, ResolutionHistoryAgrees.of_kept after, preserves accounted,
    waiting held (unwaiting_of_resolutions noResolution), lost.append due, skips, leads⟩
  simpa only [resolutions_append, noResolution, List.append_nil] using trace

theorem OpenResolutionRelOf.skips_of_silent
    (before : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (silent : downs crossed = [] := by rfl) :
    SkipsReported config key cookieKey deviceMtu (log ++ es) := by
  obtain ⟨base, _, _, _, _, _, _, _, skips, -⟩ := before
  exact skips.of_silent base after (by rw [downs_append, silent, List.append_nil])

theorem OpenResolutionRelOf.leads
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h) : ResetsLead mem s log := by
  obtain ⟨_, _, _, _, _, _, _, _, _, leads⟩ := related
  exact leads

theorem OpenResolutionRelOf.pairsOnce
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h) : PairsOnce mem s :=
  related.1.pairsOnce

theorem OpenResolutionRelOf.leads_of_silent
    (before : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (free : PairsFree mem next) (waits : OpeningWaits mem next (log ++ es)) (known : TcpTop.HandshakesKnown mem next (log ++ es))
    (silent : downs crossed = [] := by rfl) : ResetsLead mem next (log ++ es) :=
  before.leads.silent before.1 after free waits known (by rw [downs_append, silent, List.append_nil])

/-- What a step of the host sends. -/
theorem OpenResolutionRelOf.skips_of_kept
    (before : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (kept : SkipsKept config key cookieKey deviceMtu log es) :
    SkipsReported config key cookieKey deviceMtu (log ++ es) := by
  obtain ⟨_, _, _, _, _, _, _, _, skips, -⟩ := before
  exact kept skips

/-- An ordinary step that hands nothing down and takes no refusal from IP. -/
theorem OpenResolutionRelOf.of_silent {opens : conn.Ends → Prop}
    (before : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (names : NamesOk mem settled next (log ++ es))
    (quiet : crossed.filterMap crossedResolution = []) (rows : RowsKept mem s next opens) (free : PairsFree mem next)
    (waits : OpeningWaits mem next (log ++ es)) (known : TcpTop.HandshakesKnown mem next (log ++ es))
    (retired : RetiresWaits mem s next es)
    (whole : ∀ why, .unsent why ∉ crossed := by simp) (silent : downs crossed = [] := by rfl) :
    OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next (log ++ es) (h ++ crossed) :=
  before.of_ordinary after names quiet (·.of_rowsKept rows) (·.of_retired · rows retired)
    (.of_crossed rfl before.1.kept after.kept whole) (before.skips_of_silent after silent)
    (before.leads_of_silent after free waits known silent)

/-- `of_silent` of a step that opens no connection. -/
theorem OpenResolutionRelOf.of_rowsKept
    (before : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (after : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ es) (h ++ crossed))
    (names : NamesOk mem settled next (log ++ es))
    (quiet : crossed.filterMap crossedResolution = []) (rows : RowsKept mem s next)
    (owed : OwedAfter laws s next log es) (settles : TcpTop.SettledKept mem s next) (cleared : ClearsWaits mem s next es)
    (whole : ∀ why, .unsent why ∉ crossed := by simp) (silent : downs crossed = [] := by rfl)
    (closed : ∀ x ∈ crossed, ¬ MayOpen x := by simp [MayOpen]) :
    OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next (log ++ es) (h ++ crossed) :=
  before.of_silent after names quiet rows (before.leads.free.of_rows before.pairsOnce rows.pairs)
    (before.leads.waits.owed_after before.1 after closed owed rows.connections)
    (before.leads.known.kept before.1 after settles fun _ _ inside => closed _ inside trivial) cleared.toRetiresWaits whole silent

/-- What can be finished in the strict form can be finished in the open one. -/
theorem recoverable_open {t : Nat} (base : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (allowed : (openResolutionForm config deviceMtu key cookieKey settled).Allowed log)
    (can : (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled).Recoverable log t) :
    (openResolutionForm config deviceMtu key cookieKey settled).Recoverable log t := by
  obtain ⟨ext, own, from_, finished, skips, -⟩ :=
    TcpLayerTopRefusals.recoverable_answered base.toRel allowed.2.2 (form_recoverable_weaken can)
  exact ⟨ext, own, from_, finished_with_resolution allowed own finished skips⟩

theorem OpenResolutionRelOf.onTime {t t' : Nat}
    (after : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s (log ++ es) h)
    (before : OnTime (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled)
      log es t t') :
    OnTime (openResolutionForm config deviceMtu key cookieKey settled) log es t t' := by
  rintro ⟨suffix, own, fromNow, finished, _⟩
  exact recoverable_open after.1 (open_resolution_kept after).allowed (before ⟨suffix, own, fromNow, finished⟩)

end

/-- Keep the open relation when the lower layer delivers a resolution failure. -/
theorem OpenResolutionRelOf.failed
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (lasting : Lasting settled) (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h) :
    ∃ next names, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧ ToldFrom mem s token names ∧
      OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next
        (log ++ [.resolution (.failed token.val names)]) (h ++ [.failed token.val]) := by
  obtain ⟨base, named, waits, trace, agrees, accounted, held, lost, skips, leads⟩ := related
  obtain ⟨next, names, run, told, kept, afterTrace, crossing, written⟩ :=
    failed_v6_keeps_open now token nonzero base trace agrees accounted
  obtain ⟨_, _, rows, _⟩ := base.witness
  obtain ⟨_, counted, _⟩ := rows.1.count_ok
  have pairs : RowsRel mem (fun _ old row => HeldAs old row ∧
      TcpEffect.PairKept (fun _ => False) (TcpEffect.pairOf row) (TcpEffect.pairOf old)) s next :=
    .of_failed_rows laws (fun row => by split <;> exact ⟨.of_eq rfl, .refl _⟩) counted run
  have free := leads.free.of_rows rows.1.unique_tcb (pairs.mono fun _ _ _ => And.right)
  have host := TcpLayerNoHangs.HostKept.of_failed (scope := .still) laws (.refl _) run
  have rows := RowsRel.of_failed laws counted run
  refine ⟨next, names, run, told, kept, named.of_quiet lasting base.kept kept.kept kept.only_logged (by simp [tookAbove])
    (rows.mono fun _ _ _ same => same.1.toHeldAs) (named.opened.of_hostless rfl), _, afterTrace, crossing, written, ?_,
    lost.append (by simp [LossesDue, LossDue]), skips.resolution, free, leads.syns.append .of_noSyn,
    leads.waits.quiet base kept (by simp [MayOpen]) (host.stays id) (pairs.connections id),
    leads.known.kept base kept (TcpTop.NumbersKept.of_kept host).settled (by simp)⟩
  -- The marks that are gone are those of the lookup that failed.
  refine held.of_rel (by simp) rows fun _ old _ _ _ ⟨same, mark⟩ _ => ⟨same.toHeldAs, ?_⟩
  by_cases ended : old.incarnation.wait_v6 = token
  · exact .failed names (by rw [ended]; exact List.mem_singleton_self _)
  · exact .kept (mark.trans (ite_eq_right ended))

/-- The local failure records an untimed event and keeps the TCP log
finishable at the same call. -/
theorem tcp_resolution_failed_within
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {g : List (CallsEv Msg)} {T : U64}
    {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv}
    (token : U128) (nonzero : token ≠ 0#u128)
    (related : Within (OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled)
      (openResolutionForm config deviceMtu key cookieKey settled) g T s h)
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s T token = ok next ∧
      Within (OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled)
        (openResolutionForm config deviceMtu key cookieKey settled) g T next (h ++ [.failed token.val]) := by
  obtain ⟨log, ready, stamped⟩ := related
  obtain ⟨next, names, run, _, after⟩ := ready.failed lasting T token nonzero
  refine ⟨next, run, Within.grow (es := [.resolution (.failed token.val names)]) stamped after
    (fun _ member _ timed => ?_) (after.onTime (onTime_resolution (form_allowed_strict after.1.kept.allowed
      after.2.1.refused) ?_))⟩
  · obtain rfl := List.mem_singleton.mp member
    cases timed
  · rw [← resolution_latest]
    exact Nat.le_max_right _ _

#print axioms tcp_resolution_failed_within
#print axioms OpenResolutionRelOf.failed

end TcpLayerTopJoin
