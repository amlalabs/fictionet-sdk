import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredSlot
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredTrace
import TcpLayer.Lemmas.Timers.Tick.Probe.Unexpired
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

/-! # The host across a timeout of the probes' timer

`rel_probed`: a host whose slot probes the peer's closed window, below R2 and its user
timeout not run out, keeps `TcpTopRel` when that row counts the timeout and owes a probe
(`probedRow`). The log gains `rowProbeEntries` of the row's record. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickReads (csAppend extendMany tickTag)
open TcpLayerTopTimersTickSlot
open TcpLayerRetransmitTimeout (firstR1 r1Reached r2Due since zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The probes' entries close nothing, end no hand-off and clear no estimate. -/
theorem rowProbeEntries_plain {row : conn.Conn Bf Rn} {now : U64} {e : Entry Msg}
    (member : e ∈ rowProbeEntries row now) :
    e = .probeExpired now.val ∨ e = .negativeAdvice now.val ∨
      e = .report now.val .excessiveRetransmission := by
  unfold rowProbeEntries probeEntries expiryEntries at member
  simp only [List.mem_cons, List.mem_append] at member
  rcases member with same | advice | report
  · exact Or.inl same
  · split at advice
    · exact Or.inr (Or.inl (List.mem_singleton.mp advice))
    · cases advice
  · split at report
    · exact Or.inr (Or.inr (List.mem_singleton.mp report))
    · cases report

/-- The row's queued reports and the host's agree after the first report of R1. -/
theorem reports_probed {row : conn.Conn Bf Rn} {now wake : U64} {l : List (CallsEv Msg)} {nm : Nat}
    {pair : Lookup.Pair AddressesRoutes.Address}
    (pending : row.reports.pending = true ↔ rowPendingReports row ≠ []) :
    ((probedRow row now wake).reports.pending = true ↔
      rowPendingReports (probedRow row now wake) ≠ []) ∧
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ report, (nm, report) ∈ prs ↔ report ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ (rowProbeEntries row now).map (closeEv nm pair)) = some prs' ∧
        prs'.Nodup ∧
        ∀ n report, (n, report) ∈ prs' ↔
          ((n, report) ∈ prs ∧ n ≠ nm) ∨
            (n = nm ∧ report ∈ rowPendingReports (probedRow row now wake)) := by
  set report := TcpEffect.probeCounts row && (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row) with reportDef
  have flags : ((probedRow row now wake).reports.pending = true ↔
        rowPendingReports (probedRow row now wake) ≠ []) ∧
      ∀ x, x ∈ rowPendingReports (probedRow row now wake) ↔ x ∈ rowPendingReports row ∨
        (report = true ∧ x = .excessiveRetransmission) := by
    cases fresh : report with
    | false =>
      have same : (probedRow row now wake).reports = row.reports := by
        change (TcpEffect.timedOut row).reports = _
        cases handoff : row.retrans.first_handoff with
        | Deferred => rw [TcpEffect.timedOut_put_off handoff]
        | None =>
          rw [reportDef, TcpEffect.probeCounts, handoff, Bool.true_and] at fresh
          rw [TcpEffect.timedOut_counted handoff]
          change TcpLayerRetransmitTimeout.r1Reports row = _
          unfold TcpLayerRetransmitTimeout.r1Reports
          rw [fresh]; rfl
      have reports : rowPendingReports (probedRow row now wake) = rowPendingReports row := by
        unfold rowPendingReports
        rw [same]
      rw [reports, same]
      exact ⟨pending, fun x => by simp⟩
    | true =>
      have parts := fresh
      rw [reportDef, Bool.and_eq_true] at parts
      obtain ⟨counts, parts⟩ := parts
      have told := parts
      rw [Bool.and_eq_true] at parts
      have untold : row.retrans.r1_advised = false := by
        have first := parts.1
        unfold firstR1 at first
        rw [Bool.and_eq_true] at first
        simpa using first.2
      have on : row.settings.reports = conn.ReportSwitch.On := by
        have switched := parts.2
        unfold TcpLayerRetransmitTimeout.reportsOn at switched
        cases switch : row.settings.reports <;> simp_all
      have fresh' : TcpLayerTopTimersTickReturnRows.r1Fresh row = true := by
        unfold TcpLayerTopTimersTickReturnRows.r1Fresh
        rw [untold, on]
      have same : (probedRow row now wake).reports =
          TcpLayerTopTimersTickReturnRows.r1Reports row := by
        change (TcpEffect.timedOut row).reports = _
        rw [TcpEffect.timedOut_counted (TcpEffect.probeCounts_iff.mp counts)]
        change TcpLayerRetransmitTimeout.r1Reports row = _
        unfold TcpLayerRetransmitTimeout.r1Reports TcpLayerTopTimersTickReturnRows.r1Reports
        rw [told, untold, on]
        rfl
      refine ⟨TcpLayerTopTimersTickReturnEvents.pending_r1 same pending, fun x => ?_⟩
      rw [TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 same x, fresh']
  refine ⟨flags.1, fun prs reads unique matched => ?_⟩
  obtain ⟨next, readNext, uniqueNext, matchNext⟩ :=
    TcpLayerTopTimersTickReturnEvents.retEvs_prs (p := pair) (t := now.val)
      flags.2 prs reads unique matched
  refine ⟨next, ?_, uniqueNext, matchNext⟩
  have folded : pendingReportsFrom prs ((rowProbeEntries row now).map (closeEv nm pair)) =
      some (if report then upsertReport prs nm .excessiveRetransmission else prs) := by
    unfold rowProbeEntries
    rw [← reportDef]
    generalize (TcpEffect.probeCounts row && r1Reached row) = advice
    cases advice <;> cases report <;> rfl
  unfold pendingReports at reads readNext ⊢
  rw [pendingReportsFrom_append, reads, Option.bind_some,
    TcpLayerTopTimersTickReturnEvents.pendingReportsFrom_retAll] at readNext
  rw [pendingReportsFrom_append, reads, Option.bind_some, folded]
  exact readNext

/-- What a host is after its slot `at_` counted a probe timeout, `log` the entries it logged:
the relation, the reading with the entries at the end of the slot's record, and the entries'
time. -/
structure Probed {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : Aeneas.Std.U32) (s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg))
    (l evs : List (CallsEv Msg)) (h : List LayerEv) (now : Nat) (nm : Nat)
    (pre : List (Inc Msg)) (inc' : Inc Msg) : Prop where
  rel : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ evs) h
  reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
    (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey)
  rows : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ evs)
  notBefore : NotBeforeInv deviceMtu mem laws s' cs' (l ++ evs)
  due : DueInv deviceMtu mem laws s' cs' (l ++ evs)
  others : ∀ n, n ≠ nm → cs' n = cs n
  record : cs' nm = pre ++ [inc']
  atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now evs
  own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e
  onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
    l evs now now

theorem rel_probed {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now wake : U64} {cs : Nat → List (Inc Msg)}
    {pre : List (Inc Msg)} {inc : Inc Msg}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (rowClock : row.now = now)
    (present : SlotSome mem s at_ row) (last : cs (slotRecordId at_ row) = pre ++ [inc])
    (four : HasFourTuple row.state) (notTw : row.state ≠ .TimeWait) (owes : row.owes = true)
    (probing : TcpEffect.probing row = true) (ended : row.timers.persist.val ≤ now.val)
    (first : row.retrans.probe_ms = 0#u64 → TcpEffect.probeDue row now = true)
    (finPast : TcpLayerTopRowReads.FinPastIss row) (timer : ProbeTimer row inc.agreed (entries inc.log))
    (unexpired : Unexpired (cs (slotRecordId at_ row)) now)
    (below : row.retrans.first_handoff = .None → ∃ el, seq.sub0 now (since row) = ok el ∧ r2Due row el = false)
    (settled : wake.val = min row.timers.retransmit.val
      (min seq.FAR.val (min row.timers.time_wait.val
        (min (TcpEffect.probeAgainAt row now).val row.timers.idle.val))))
    (update : SlotUpdate mem s s' at_ (probedRow row now wake))
    (reportsKept : s.reports_owed = true → s'.reports_owed = true)
    (adviceKept : s.advice_owed = true → s'.advice_owed = true)
    (reportsRaised : (probedRow row now wake).reports.pending = true → s'.reports_owed = true)
    (adviceRaised : (probedRow row now wake).retrans.negative_advice_owed = true →
      s'.advice_owed = true) :
    let es := rowProbeEntries row now
    Probed laws config key cookieKey deviceMtu s' cs
      (csAppend cs (slotRecordId at_ row) pre inc (es.map Ev.entry)) l
      (es.map (closeEv (slotRecordId at_ row) inc.pair)) h now.val (slotRecordId at_ row) pre
      (TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only
  set nm := slotRecordId at_ row with nmDef
  set es : List (Entry Msg) := rowProbeEntries row now with esDef
  set evs := es.map (closeEv nm inc.pair) with evsDef
  set records := csAppend cs nm pre inc (es.map Ev.entry) with recordsDef
  set after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry) with afterDef
  have slot := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due present
  have live : row.state ≠ .Closed := ne_closed_of_ft four
  have latest : (cs nm).getLast? = some inc := by rw [last]; simp
  have matched := rmi_last_of_slot (inc := inc) slot live latest
  have wf := slot.slot_wf.connected four
  have fields := TcpEffect.probing_iff.mp probing
  have quiet : row.send.max = row.send.una := fields.2.1
  have bounds : TcpLayerTopFrame.RowBounds row :=
    ⟨wf.iss_le_una, wf.una_le_next.trans wf.next_le_max, by
      rw [quiet, Nat.sub_self]; decide⟩
  have noFin := TcpEffect.fin_not_sent_of_probing probing
    (fun at' sent => (finPast four at' sent).2)
    (fun at' sent => (wf.fin_sent at' sent).2) wf.una_le_next
  have waits := TcpLayerTopTimersTickRow.windowWaits_true_of_probing matched four notTw
    ⟨wf.una_le_next, wf.next_le_max⟩ probing noFin
  have closed : zeroWindow row = true := by
    have past : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => by
      have := fields.2.2.1
      rw [same] at this
      exact Nat.lt_irrefl _ this
    simp [zeroWindow, past, fields.1]
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by rw [last]; simp
  have valid := (reads.1 nm named).incOk inc member
  have oldTimes := rel.clock_inv.host_time_le
  have timed : ∀ ev ∈ inc.log, ∀ t, ev.time = some t → t ≤ now.val := by
    rw [← clock]
    exact TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
      (fun ev found t eq => oldTimes _ (TcpLayerTopRecoverable.mem_subLog found) t eq) inc member
  have logged := probeEntries_ok valid matched.no_pending_obl timed waits
    (matched.window_probe_sync.stall four notTw (by simp only [windowWaits, Bool.and_eq_true] at waits; exact waits.1))
    timer closed quiet matched.settings_sync.2.2.1 below
    (unexpired inc latest)
  have matchAfter : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) nm
      (probedRow row now wake) after :=
    rowMatchesInc_probeEntries matched four notTw bounds ⟨wf.una_le_next, wf.next_le_max⟩
      probing noFin timer logged.pending
  have grown : entries after.log = entries inc.log ++ es := by
    rw [afterDef, TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have proto : after.proto = inc.proto := by
    show proj (entries after.log) = _
    rw [grown]
    exact proj_append_timerOnly _ _ fun e found => timerOnly_of_mem found
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
      tcpEndpointConfig (toHostLog (l ++ evs)) records (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, evsDef, toHostLog_closeEvs]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens reads named last (t := now.val)
      rfl es (fun e found t eq => by rw [← clock]; exact oldTimes e found t eq) ?_ ?_ ?_ ?_
      rows.handOffs_complete ?_ logged.ok
    · intro e found
      rcases rowProbeEntries_plain found with rfl | rfl | rfl <;> rfl
    · intro e found
      rcases rowProbeEntries_plain found with rfl | rfl | rfl <;> trivial
    · intro t found
      rcases rowProbeEntries_plain found with no | no | no <;> cases no
    · intro endedAfter
      change TcpProtoSpec.ended after.proto = true at endedAfter
      rw [proto, matched.not_ended] at endedAfter
      cases endedAfter
    · intro t found
      rcases rowProbeEntries_plain found with no | no | no <;> cases no
  have facts : ∀ x ∈ evs, x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧
      x.time = some s.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
    intro x found
    obtain ⟨e, present', rfl⟩ := List.mem_map.mp found
    rw [clock]
    rcases rowProbeEntries_plain present' with rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have tags : ∀ x ∈ es.map (tickTag inc.pair),
      x.ev.isOpen = false ∧ x.ev.time = some s.clock.val := by
    intro x found
    obtain ⟨e, present', rfl⟩ := List.mem_map.mp found
    rw [clock]
    rcases rowProbeEntries_plain present' with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have noHandoff : ∀ u, Entry.wire (.closed u .handOff) ∉ es := by
    intro u found
    rcases rowProbeEntries_plain found with no | no | no <;> cases no
  obtain ⟨_, _, _, pending, _⟩ := rel.host_queue.pending_reports_match
  obtain ⟨pendingAfter, reportsAfter⟩ :=
    reports_probed (now := now) (wake := wake) (l := l) (nm := nm) (pair := inc.pair)
      (pending at_ row present)
  have newRecord : records nm = pre ++ [after] := by
    rw [recordsDef]; unfold csAppend; rw [ite_eq_left rfl]; rfl
  have oldRecords : ∀ n, n ≠ nm → records n = cs n := by
    intro n other
    rw [recordsDef]; unfold csAppend; exact ite_eq_right other
  have goodSlot : SlotInv laws config key cookieKey deviceMtu records (l ++ evs) s'.clock
      s'.reports_owed s'.advice_owed at_ (probedRow row now wake) := by
    rw [update.clock]
    exact slotInv_probed slot four owes rowClock probing ended first settled
      (fun off => Bool.eq_false_iff.mpr fun raised => by rw [reportsRaised raised] at off; cases off)
      (fun off => Bool.eq_false_iff.mpr fun raised => by rw [adviceRaised raised] at off; cases off)
      last newRecord rfl proto grown (fun e found => by rcases rowProbeEntries_plain found with rfl | rfl | rfl <;> trivial)
      (fun e found => by rcases rowProbeEntries_plain found with rfl | rfl | rfl <;> rfl)
      (fun probed => by
        subst rowClock
        exact againBy_expired waits (timer.counted ((matched.window_probe_sync.asks four notTw).handoff probed))
          (matched.rto_sync four).2.2) waits logged.pending matchAfter
  have framed : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ evs) h ∧
      ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ evs) ∧
        DueInv deviceMtu mem laws s' cs' (l ++ evs) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧ cs' = records := by
    refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := es.map (tickTag inc.pair))
      (quiet := fun e found => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
        exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
      (receiveQuiet := fun e found => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
        exact TcpLayerTopTimersTickCloseLog.closeEv_receiveQuiet _ _ _)
      (recordsFit := fun cs' => cs' = records) (stillReopen := fun _ => rfl)
      (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff noHandoff)
      (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay (.inl (by
        rw [show proj es = [] from proj_append_timerOnly [] es fun e found => timerOnly_of_mem found]; rfl)))
      (timer := .none (List.any_eq_false.mpr fun x found => by
        obtain ⟨e, present', rfl⟩ := List.mem_map.mp found
        rcases rowProbeEntries_plain present' with rfl | rfl | rfl <;> exact Bool.false_ne_true))
      (hdtw := fun _ past _ _ le => ⟨past.retransmit, .of_ne notTw, fun _ _ _ => .inl (Nat.lt_of_not_le fun over =>
        TcpEffect.probeAgainAt_later row now (Nat.lt_of_lt_of_le (by decide) wf.rto_min)
          ⟨over.trans (clock ▸ le), (over.trans le).trans_lt rel.clock_inv.clock_lt_far⟩)⟩)
      rel present update reportsKept adviceKept rfl rfl rfl (Or.inl rfl) live (Or.inl rfl)
      (fun _ bit => ⟨live, by
        change ((TcpEffect.timedOut row).cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at bit
        rwa [TcpEffect.timedOut_bit row _ (by rewrite [conn.COLD_RX_eq, conn.COLD_DEFERRED_eq]; decide)] at bit⟩)
      (toHostLog_closeEvs nm inc.pair es)
      (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged fun e found => by
        rcases rowProbeEntries_plain found with rfl | rfl | rfl <;> rfl)
      (fun x found => (tags x found).1) (fun x found => (tags x found).2)
      (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent rel.kept fun x found => by
        obtain ⟨a, b, c, d, _⟩ := facts x found; exact ⟨a, b, c, d⟩)
      (fun x found => (facts x found).2.2.2.2.1)
      (fun _ owed x found => (facts x found).2.2.2.2.2 owed)
      reportsAfter pendingAfter reads rows notBefore due ?_
    intro _
    refine ⟨records, after, hostRead, oldRecords, ⟨pre, inc, last, newRecord, rfl, rfl, rfl, rfl⟩,
      rows.reopen_no_syn_data nm named inc member, ?_, ?_, goodSlot,
      (fun no _ => absurd no live), (fun _ => matchAfter), rfl⟩
    · intro listening
      have ended_ := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen after.toConn listening
      change TcpProtoSpec.ended after.proto = true at ended_
      rw [proto, matched.not_ended] at ended_
      cases ended_
    · rw [proto]
      exact rows.all_syns_ws nm named inc member
  obtain ⟨post, chosen, postReads, postRows, postNotBefore, postDue, _, same⟩ := framed
  subst same
  have atClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      s.clock.val evs :=
    TcpLayerTopTimersTickShared.at_of_time_list _ fun x found => (facts x found).2.2.2.2.1
  have own : ∀ e ∈ evs,
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
    fun x found => ⟨(facts x found).1, (facts x found).2.1⟩
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs records l evs s.clock.val
      at_ row (probedRow row now wake) pre inc after :=
    { slot := present, at_row := update.at_row, count := update.count, other := update.other,
      generation_eq := rfl, host_generation := update.generation, cs_nm := last,
      cs'_nm := newRecord, cs'_other := oldRecords, start_eq := rfl, pair_eq := rfl,
      carried_eq := rfl, agreed_eq := rfl, match0 := matched,
      quiet := fun x found => by
        rw [evsDef, toHostLog_closeEvs] at found
        obtain ⟨tag, tagged, rfl⟩ := List.mem_map.mp found
        exact ⟨tag, rfl, tags tag tagged⟩
      clk_le := by rw [update.clock], reports_owed := reportsKept }
  have onTime := (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step (reduced := false)
    rel reads rows post postReads postRows step update.clock live rfl proto atClock own
    (fun _ found t feedback same => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp found
      cases x <;> simp [closeEv] at same)).2.2
  rw [clock] at onTime atClock
  exact ⟨post, postReads, postRows, postNotBefore, postDue, oldRecords, newRecord, atClock, own,
    onTime⟩

end TcpLayerTopTimersTickProbe
