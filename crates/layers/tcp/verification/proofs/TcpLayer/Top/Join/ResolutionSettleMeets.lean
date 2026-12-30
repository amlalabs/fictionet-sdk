import TcpLayer.Top.Join.ResolutionMeets
import TcpLayer.Top.Join.ResolutionCallbacks
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Lemmas.ResolutionOnTime
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.WaitersHeldCalls

/-! The open TCP resolution proof with closed-row settlement and addressed
report pulls. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem OpenResolutionRelWithSettle.start {s : Tcp M Bf Rn Rw Ow}
    (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] [])
    (untagged : TcpLayerTop.RowsUntagged mem s.rows) (runs : rowRuns mem s.rows = config.rowRuns) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s [] [] := by
  have hbase := OpenResolutionRel.start initial untagged runs
  obtain ⟨base, named, rest⟩ := hbase
  exact ⟨kept_empty_with_settle (open_resolution_kept ⟨base, named, rest⟩).allowed, [],
    base, named.mono fun _ _ => False.elim, rest⟩

theorem OpenResolutionRelWithSettle.with_too_big {s : Tcp M Bf Rn Rw Ow}
    {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with too_big := next } log h := by
  obtain ⟨hk, hBase, baseRel⟩ := related
  exact ⟨hk, hBase, baseRel.with_too_big next⟩

/-- The one event a settlement of the place `at_` of the host `s` that answered `did` puts in the log.
The row at the place decides which. -/
inductive SettleEvent (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) :
    Bool → TcpSettleEv → Prop
  /-- It cleared nothing. -/
  | noop : SettleEvent mem s at_ false (.settleNoop at_.val)
  /-- It cleared a row that owed no reset. -/
  | clean {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (free : row.reset = .None) : SettleEvent mem s at_ true (.settleClean at_.val)
  /-- It gave the reset the row owed to the host, and cleared the row. -/
  | flush {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (owes : row.reset ≠ .None) : SettleEvent mem s at_ true
        (.settleFlush at_.val s.clock.val (tcpNameId { row := at_, generation := row.generation }))

/-- The host and the answer decide the event. -/
theorem SettleEvent.one {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {did : Bool} {e e' : TcpSettleEv}
    (event : SettleEvent mem s at_ did e) (event' : SettleEvent mem s at_ did e') : e = e' := by
  have same {row row' : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row')) : row = row' :=
    Option.some.inj (Library.ok_inj (read.symm.trans read'))
  cases event with
  | noop => cases event'; rfl
  | clean read free => cases event' with
    | clean => rfl
    | flush read' owes => exact (owes (same read read' ▸ free)).elim
  | flush read owes => cases event' with
    | clean read' free => exact (owes ((same read read').symm ▸ free)).elim
    | flush read' => rw [same read read']

/-- In-place closed-row settlement (`Tcp::settle`) preserves
`OpenResolutionRelWithSettle` at any call time `now`, with one event of its own. -/
theorem tcp_settle_keeps_open_resolution
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) (at_ : Usize)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ did next e, Tcp.settle mem s at_ = ok (did, next) ∧ SettleEvent mem s at_ did e ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next
        (log ++ [e]) (h ++ [.above (.call (.inr (.inl at_))), .up (.answer (.inr (.inl did)))]) ∧
      r.At (r.clock log now) [e] ∧
      OnTime r log [e] (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨topInv, named, waits, trace, agrees, accounted, held, lost, skips, runs⟩ := baseRel
  obtain ⟨did, next, es₀, hrun, _, same, hes, topInv', hOT⟩ := TcpLayerSettle.settle_step at_ topInv
  have hwaits' := TcpLayerSettle.settle_waiters_accounted laws accounted hrun
  have runs' := (TcpLayerSackInv.rowRuns_of_places laws
    (TcpLayerSettle.settle_kept (scope := .any) laws hrun (.refl s)).table.runs).trans runs
  have hlatest :
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (project log) =
        r.latest log := by
    rw [settle_latest_eq hk.allowed.2]
    exact ((resolution_latest (project log)).trans (strict_latest (project log))).symm
  have hClockLe : s.clock.val ≤ r.clock log now := by
    rw [topInv.clock_inv.clock_eq, hlatest]
    exact Nat.le_max_right _ _
  have changeRows : next.rows = s.rows ∨ Cleared mem at_ s next := by
    obtain ⟨_, -, rows, -⟩ := topInv.witness
    rcases settle_rows laws (rows.1.count_ok.imp fun _ found => found.1) hrun with
      ⟨-, unchanged, -⟩ | ⟨-, cleared, -⟩
    · exact .inl (congrArg Tcp.rows unchanged)
    · exact .inr cleared
  have rows : RowsKept mem s next ∨ Cleared mem at_ s next :=
    changeRows.imp RowsKept.of_rows id
  have heldAfter {es : List (CallsEv Msg)} (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) :
      WaitersHeld mem next (project log ++ es) := by
    obtain ⟨_, -, rows', -⟩ := topInv.witness
    refine held.of_settle quiet rows'.1.gen_mono rows ?_
    rcases changeRows with same | cleared
    · exact .of_rows same
    · intro i old row prior slot _ live changed
      by_cases here : i = at_
      · subst i
        exact (live (cleared.closed row slot)).elim
      · have previous := (cleared.elsewhere i row here).mp slot
        obtain rfl := SlotSome.unique prior previous
        exact (changed rfl).elim
  have numbered : ∀ i, tcpNameId { row := i, generation := 0#u64 } ∉
      HostForm.names (toHostLog (project log ++ es₀)) := by
    obtain ⟨_, -, rows', -⟩ := topInv'.witness
    exact fun i member => absurd (rows'.1.gen_mono i 0#u64 member).1 (by decide)
  -- The names of the cleared place count as settled from here on.
  have namesAfter {ev : TcpSettleEv} (cleared : ev.cleared = some at_.val) (hostless : toHostLog es₀ = []) :
      NamesOk mem (SettledBefore (log ++ [ev])) next (project log ++ es₀) :=
    (named.of_cleared (lasting_settledBefore log) topInv.kept topInv'.kept topInv'.only_logged
      numbered rows (named.opened.of_hostless hostless)).mono (settledBefore_of_clear cleared)
  have ofNil {l : List (CallsEv Msg)} (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (l ++ []) hBase) :
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next l hBase := by
    simpa only [List.append_nil] using inv
  cases hes with
  | stays =>
    obtain rfl := same rfl
    refine ⟨false, next, .settleNoop at_.val, hrun, .noop,
      ⟨kept_append_settle_noop at_ hk, hBase, ?_⟩,
      settle_at_settleNoop _ at_.val, settle_onTime_settleNoop hk.allowed.2 at_.val _⟩
    rw [project_append, project_settleNoop, List.append_nil]
    exact ⟨ofNil topInv', named.mono (settledBefore_append _), waits, trace, agrees, hwaits', held, lost, skips, runs⟩
  | clean read free =>
    refine ⟨true, next, .settleClean at_.val, hrun, .clean read free,
      ⟨kept_append_settle_clean at_ hk, hBase, ?_⟩,
      settle_at_settleClean _ at_.val, settle_onTime_settleClean hk.allowed.2 at_.val _⟩
    rw [project_append, project_settleClean, List.append_nil]
    refine ⟨ofNil topInv', ?_, waits, trace, agrees, hwaits', by
      simpa only [List.append_nil] using heldAfter (es := []) (by simp), lost, skips, runs'⟩
    simpa only [List.append_nil] using namesAfter (ev := .settleClean at_.val) rfl rfl
  | @flush row read owes =>
    let nm := slotRecordId at_ row
    let t₀ := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (project log)
    have refused : HostReceiveRefusedOk (project log ++ [.flushAbort t₀ nm]) (SettledBefore log) :=
      hostReceiveRefusedOk_append named.refused fun e member => by
        obtain rfl := List.mem_singleton.mp member; rfl
    have trace' : ResolutionTrace (resolutions (project log ++ [.flushAbort t₀ nm])) waits := by
      rw [resolutions_append]
      exact (List.append_nil (resolutions (project log))).symm ▸ trace
    have skips' := skips.of_silent topInv topInv' rfl
    have allowed : (openResolutionForm config deviceMtu key cookieKey (SettledBefore log)).Allowed
        (project log ++ [.flushAbort t₀ nm]) :=
      ⟨form_allowed_strict topInv'.kept.allowed refused, ⟨waits, trace'⟩, skips'⟩
    have tLe : t₀ ≤ r.latest log := by
      dsimp only [t₀]
      rw [hlatest]
    have hOT_res : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore log))
        (project log) [.flushAbort t₀ nm] (r.clock log now) (r.clock log now) := by
      rintro ⟨suffix, own, fromNow, finished, _⟩
      exact recoverable_open topInv' allowed
        (onTime_strict refused (hOT (r.clock log now) hClockLe) ⟨suffix, own, fromNow, finished⟩)
    have now_ : s.clock.val = t₀ := topInv.clock_inv.clock_eq
    refine ⟨true, next, .settleFlush at_.val t₀ nm, hrun, now_ ▸ .flush read owes,
      ⟨kept_append_settle_flush at_ t₀ nm hk allowed tLe, hBase, ?_⟩,
      settle_at_settleFlush _ at_.val t₀ nm, settle_onTime_settleFlush hk.allowed.2 tLe hOT_res⟩
    rw [project_append, project_settleFlush]
    exact ⟨topInv', namesAfter (ev := .settleFlush at_.val t₀ nm) rfl rfl, waits, trace',
      ResolutionHistoryAgrees.of_kept topInv', hwaits', heldAfter (by simp),
      lost.append (by simp [TcpLayerTopTimersRowUnsentCond.LossesDue, TcpLayerTopTimersRowUnsentCond.LossDue]), skips', runs'⟩

/-- Ordinary host calls, settlements and report pulls keep the open TCP
resolution relation. -/
theorem tcp_meets_open_resolution_with_settle :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem deviceMtu)
      (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have each := fun log => tcp_meets_open_resolution (mem := mem) (laws := laws) (config := config)
    (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu) (lasting_settledBefore log)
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
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨a, s', hrun, hhands, hsteps⟩ := base.arrive now b baseRel evidence
    have hdone := TcpEffect.takes_arrive_answer_done hrun
    subst a
    refine ⟨.Done, s', hrun, hhands, ?_⟩
    rcases hsteps with delivered | untaken
    · obtain ⟨es, hactive, hat, hon, _, _⟩ := delivered
      have baseAfter : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) s'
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
    have base := each log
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
        obtain ⟨did, next, e, hrun, -, nextRel, hat, hon⟩ :=
          tcp_settle_keeps_open_resolution now at_ rel
        have hcall : (tcpHostApiWithSettleOn mem deviceMtu).call s now (.inr (.inl at_)) =
            ok (.inr (.inl did), next) := by
          dsimp only [tcpHostApiWithSettleOn]
          rw [hrun, bind_ok]
          rfl
        exact ⟨.inr (.inl did), next, [e], hcall, nextRel, hat, hon⟩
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
            prior ++ pulled report, by simpa only [project_append, project_addressedReportEvents, settledBefore_append_report] using after⟩
        · rw [settle_clock_eq kept.allowed.2]; exact settle_at_report report timed
        · rw [settle_clock_eq kept.allowed.2]; exact settle_onTime_report kept.allowed.2 report deadline
  · intro s log h now rel
    have base := each log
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
      have baseAfter1 : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
          (project (log ++ es.map TcpSettleEv.base) ++ es')
          ((hBase ++ pulled (.Up x)) ++ [.above (.refusal why)]) := by
        simpa only [project_append, project_map_base, settledBefore_append_base, pulled, List.append_assoc,
          List.singleton_append] using baseAfter'
      have baseMid : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s'
          (project (log ++ es.map TcpSettleEv.base)) (hBase ++ pulled (.Up x)) := by
        simpa only [project_append, project_map_base, settledBefore_append_base] using baseAfter
      have nextRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s''
          (log ++ es.map TcpSettleEv.base ++ es'.map TcpSettleEv.base)
          (h ++ [.up (.record x), .above (.refusal why)]) := by
        simpa only [pulled, liftEv, liftAsked, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] using step_base afterRel.1 baseMid baseAfter1
      have hok' := afterRel.1.allowed.2
      refine ⟨s'', es'.map TcpSettleEv.base, hrun', nextRel, ?_, ?_⟩
      · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base]
        exact settle_at_map_base hat'
      · rw [settle_clock_eq hok']
        have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
            (project (log ++ es.map TcpSettleEv.base)) es'
            ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
              (project (log ++ es.map TcpSettleEv.base)) now)
            ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
              (project (log ++ es.map TcpSettleEv.base)) now) := by
          simpa only [project_append, project_map_base, settledBefore_append_base] using hon'
        exact settle_onTime_of_base hok' hon1
  · intro s log h rq _
    have base := each log
    cases rq
  · intro s log h now rq _
    have base := each log
    cases rq
  · intro s log h now rel
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨o, prepared, es, hread, basePrep, hat, hsend, hquiet⟩ := base.prepare now baseRel
    have prepRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu prepared
        (log ++ es.map TcpSettleEv.base) h := by
      have h0 := step_base hk baseRel (xs := []) (by simpa only [List.append_nil] using basePrep)
      simpa only [List.map_nil, List.append_nil] using h0
    have basePrepProj : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) prepared
        (project (log ++ es.map TcpSettleEv.base)) hBase := by
      simpa only [project_append, project_map_base, settledBefore_append_base] using basePrep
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
        have baseAfterProj : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.down (.unit hd.requested out'.val)]) := by
          simpa only [project_append, project_map_base, settledBefore_append_base] using baseAfter
        refine ⟨s'', out', es'.map TcpSettleEv.base, hrun, hlen',
          step_base prepRel.1 basePrepProj baseAfterProj, ?_, ?_⟩
        · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base, settledBefore_append_base] using hon'
          exact settle_onTime_of_base hok' hon1
      · intro f
        obtain ⟨s'', es', hrun, baseAfter, hat', hon'⟩ := hunsent f
        have baseAfterProj : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.down (.request hd.requested), .unsent f]) := by
          simpa only [project_append, project_map_base, settledBefore_append_base] using baseAfter
        refine ⟨s'', es'.map TcpSettleEv.base, hrun,
          step_base prepRel.1 basePrepProj baseAfterProj, ?_, ?_⟩
        · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base, settledBefore_append_base] using hon'
          exact settle_onTime_of_base hok' hon1
      · obtain ⟨s'', es', hrun, ⟨baseAfter, hdefers⟩, hat', hon'⟩ := hdef
        have baseAfterProj : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.deferred (callTime now)]) := by
          simpa only [project_append, project_map_base, settledBefore_append_base] using baseAfter
        refine ⟨s'', es'.map TcpSettleEv.base, hrun,
          ⟨step_base prepRel.1 basePrepProj baseAfterProj, ?_⟩, ?_, ?_⟩
        · rcases hdefers with hnone | ⟨d, rfl, hdefD, htimeD, hwaitsD⟩
          · exact Or.inl fun e he => by
              obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
              exact hnone e₀ he₀
          · refine Or.inr ⟨.base d, rfl, hdefD, ?_, ?_⟩
            · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base]
              exact htimeD
            · intro e hw
              cases e with
              | base e₀ => exact settle_asks_base (hwaitsD e₀ hw)
              | settleNoop _ | settleClean _ | settleFlush _ _ _ | pullReport _ => cases hw
        · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm config deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base, settledBefore_append_base] using hon'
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
          rw [settle_due_iff, project_append, project_map_base, settledBefore_append_base]
          exact hdue w hw hlt
        · rw [settle_latest_eq hok', settle_recoverable_iff hok',
            project_append, project_map_base, settledBefore_append_base] at hrec
          have hfinBase := hfin w hw hmax hrec
          change (openResolutionFormWithSettle config deviceMtu key cookieKey).Finished
            (log ++ es.map TcpSettleEv.base)
          rw [settle_finished_iff, project_append, project_map_base, settledBefore_append_base]
          exact ⟨hfinBase, hok'⟩
  · intro s log h rel
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨s', hrun, baseAfter⟩ := base.unblocked baseRel
    exact ⟨s', hrun, hk, hBase, baseAfter⟩
  · intro s log h rel
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨w, hrun, hdead⟩ := base.wake baseRel
    refine ⟨w, hrun, fun hrec t hmiss => ?_⟩
    rw [settle_latest_eq hk.allowed.2, settle_recoverable_iff hk.allowed.2] at hrec
    exact hdead hrec t (fun hrecT => hmiss ((settle_recoverable_iff hk.allowed.2 t).mpr hrecT))
  · have whole {s : Tcp M Bf Rn Rw Ow} {log h} (rel : OpenResolutionRelWithSettle mem laws config key
        cookieKey deviceMtu s log h) :
        ∃ hBase, OpenResolutionRelOf mem laws config key cookieKey deviceMtu (fun _ _ => True) s
          (project log) hBase := by
      obtain ⟨_, hBase, base, named, rest⟩ := rel
      exact ⟨hBase, base, named.mono fun _ _ _ => trivial, rest⟩
    obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ :=
      (tcp_meets_open_resolution (mem := mem) (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey) (deviceMtu := deviceMtu) (settled := fun _ _ => True)
        fun _ _ _ _ still => still).progress
    exact ⟨rank, burst,
      fun now s' rel => taken now s' (whole rel).choose_spec,
      fun now s' rel => empty now s' (whole rel).choose_spec,
      fun now s' rel => prepare now s' (whole rel).choose_spec,
      fun now s' s'' w rel hp hpull hw hne hlt => by
        obtain ⟨hBase, baseRel⟩ := whole rel
        rw [settle_clock_eq rel.1.allowed.2, open_clock_settled (fun _ _ => True)] at hlt ⊢
        exact poll now s' s'' w baseRel hp hpull hw hne hlt,
      fun now hd s' out s'' out' rel => emit now hd s' out s'' out' (whole rel).choose_spec,
      fun now hd s' f s'' rel => unsent now hd s' f s'' (whole rel).choose_spec⟩

/-- A failed resolution (`failed_v6`) keeps `OpenResolutionRelWithSettle`. Its event has no time, and
every deadline that could still be met before it can be met after it. -/
theorem tcp_resolution_failed_with_settle {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv}
    {h : List LayerEvSettle} (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.failed token.val]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨next, names, run, -, after⟩ := baseRel.failed (lasting_settledBefore log) now token nonzero
  refine ⟨next, [CallsEv.resolution (.failed token.val names)].map TcpSettleEv.base, run,
    step_base hk baseRel after, settle_at_map_base (settled := SettledBefore log) ?_,
    settle_onTime_of_base hk.allowed.2 ?_⟩
  · intro e member t timed
    obtain rfl := List.mem_singleton.mp member
    cases timed
  · rw [settle_clock_eq hk.allowed.2]
    exact after.onTime (onTime_resolution (open_resolution_kept after).allowed.1
      (by rw [← resolution_latest]; exact Nat.le_max_right _ _))

/-- A segment put off for want of the next hop's IPv6 address (`waiting_for_v6`, then `deferred`) keeps
`OpenResolutionRelWithSettle`. Its events are at the clock of the call, and every deadline that could
still be met before them can be met after them. -/
theorem tcp_resolution_waiting_with_settle
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {prior h : List LayerEvSettle} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128) (nonzero : token ≠ 0#u128)
    (before : ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu offered log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ marked next es, (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨priorLog, _, _, priorBase⟩ := before
  obtain ⟨hk, hBase, readyBase⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, -, kept, timed, onTime⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero
      ⟨project priorLog, priorBase.1⟩ prepared readyBase (lasting_settledBefore log)
  have baseAfter : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) next
      (project log ++ (events ++ [.resolution (.waiting token.val record)]))
      (hBase ++ [.waiting token.val, .deferred (callTime now)]) := by
    simpa only [List.append_assoc] using kept
  refine ⟨marked, next, _, waitRun, deferRun, step_base hk readyBase baseAfter, ?_, ?_⟩
  · rw [settle_clock_eq hk.allowed.2]
    exact settle_at_map_base timed
  · rw [settle_clock_eq hk.allowed.2]
    exact settle_onTime_of_base hk.allowed.2 onTime

#print axioms OpenResolutionRelWithSettle.start
#print axioms OpenResolutionRelWithSettle.with_too_big
#print axioms tcp_settle_keeps_open_resolution
#print axioms tcp_meets_open_resolution_with_settle
#print axioms tcp_resolution_failed_with_settle
#print axioms tcp_resolution_waiting_with_settle

end TcpLayerTopJoin
