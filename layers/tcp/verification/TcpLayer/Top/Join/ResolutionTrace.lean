import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Top.Join.ResolutionActiveFailure
import TcpLayer.Top.Join.ResolutionWaiting
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Lemmas.RowsInvPlus.Host.Unblocked

/-! Read the local resolution trace against the native connection rows. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem WaitersAccounted.marked
    {before next : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {at_ : Usize} {row : conn.Conn Bf Rn} {token : U64}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (marked : SlotSome mem next at_ row) (stored : row.incarnation.wait_v6 = token)
    (other : ∀ i r, i ≠ at_ → (SlotSome mem next i r ↔ SlotSome mem before i r)) :
    WaitersAccounted (mem := mem) next
      (resolutionWaitStep waits (.waiting token.val (some (slotRecordId at_ row)))) := by
  intro i seen present nonzero
  by_cases chosen : i = at_
  · subst i
    obtain ⟨_, _, _, left⟩ := present
    obtain ⟨_, _, _, right⟩ := marked
    obtain rfl := Option.some.inj (Library.ok_inj (left.symm.trans right))
    simp [resolutionWaitStep, stored]
  · have different : slotRecordId i seen ≠ slotRecordId at_ row :=
      fun same => chosen (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
    simpa [resolutionWaitStep, different] using accounted i seen ((other i seen chosen).mp present) nonzero

theorem WaitersAccounted.of_pull {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (frame : TcpLayerTopRowsInvPlusHost.PullRowsFrame mem before after) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  obtain ⟨prior, old, _, rfl⟩ := frame i row present
  exact accounted i prior old marked

theorem WaitersAccounted.of_step_clock
    {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat} {asked now : U64}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.step_clock mem before asked = ok (now, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run) <;>
    exact accounted.of_same_rows rfl

/-- Clearing deferrals changes scheduling fields and keeps each waiter. -/
theorem WaitersAccounted.of_clear_deferred
    {laws : TcpStorageLaws mem} {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat} {count : Usize}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : Tcp.clear_deferred mem before = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  obtain ⟨_, cleared, _, slots⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows before
    (fun _ => ⟨count, countRead⟩)
  obtain rfl := Library.ok_inj (cleared.symm.trans run)
  intro i row present marked
  obtain ⟨prior, old, rfl⟩ := (slots i row).mp present
  obtain ⟨_, _, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq _ prior
  rw [shaped] at marked ⊢
  exact accounted i prior old marked

theorem WaitersAccounted.of_unblocked
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before after : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu before log h)
    (run : (tcpTakes mem).LayerInst.unblocked before = ok after) : WaitersAccounted (mem := mem) after waits := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at run
  split at run
  · obtain ⟨_, _, rows, _, _⟩ := related.witness
    obtain ⟨_, countRead, _⟩ := rows.1.count_ok
    exact accounted.of_clear_deferred (laws := laws) countRead run
  · obtain rfl := Library.ok_inj run
    exact accounted

theorem tcp_resolution_unblocked
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : OpenResolutionRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ next, (tcpTakes mem).LayerInst.unblocked s = ok next ∧
      OpenResolutionRel mem laws config key cookieKey deviceMtu next log h := by
  obtain ⟨base, waits, trace, agrees, accounted⟩ := related
  obtain ⟨next, run, kept⟩ := TcpLayerTopRowsInvPlusHost.unblocked_step_plus base
  exact ⟨next, run, kept, waits, trace, agrees, accounted.of_unblocked base run⟩

/-- Pull and upper refusal preserve the resolution markers and their log. -/
theorem tcp_resolution_pull
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (related : OpenResolutionRel mem laws config key cookieKey deviceMtu s log h) :
    let m := tcpTakes mem
    let r := openResolutionForm config deviceMtu key cookieKey
    let Rel := OpenResolutionRel mem laws config key cookieKey deviceMtu
    ∃ p next es, m.pull s now = ok (p, next) ∧ Rel next (log ++ es) (h ++ pulled p) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧
      ∀ x, p = .Up x → ∀ why, ∃ next' es', m.refused next now why = ok next' ∧
        Rel next' (log ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (log ++ es) now) es' ∧
        OnTime r (log ++ es) es' (r.clock (log ++ es) now) (r.clock (log ++ es) now) := by
  intro m r Rel
  obtain ⟨_, witness⟩ := related.1.witness
  obtain ⟨p, next, es, run, kept, atTime, onTime, _, rows, refused⟩ :=
    TcpLayerTopRowsInvPlusHost.pull_step_plus_at now related.1 witness
  have quiet : (pulled p : List LayerEv).filterMap crossedResolution = [] := by
    cases p <;> rfl
  have after := related.of_ordinary kept quiet (fun accounted => accounted.of_pull rows)
  have clock (prefixLog : List (CallsEv Msg)) :
      r.clock prefixLog now =
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock prefixLog now :=
    resolution_clock prefixLog now
  refine ⟨p, next, es, run, after, ?_, ?_, ?_⟩
  · rw [clock]
    exact atTime
  · rw [clock]
    exact after.onTime onTime
  · intro x observed why
    subst p
    obtain ⟨next', es', result, kept', atTime', onTime', _, same⟩ := refused x rfl why trivial
    have kept'' : TcpTopInvPlus mem laws config key cookieKey deviceMtu next'
        (log ++ es ++ es') ((h ++ pulled (.Up x)) ++ [.above (.refusal why)]) := by
      simpa only [pulled, List.append_assoc, List.singleton_append] using kept'
    have after' := after.of_ordinary kept'' rfl
      (fun accounted => accounted.of_same_rows (congrArg Tcp.rows same))
    refine ⟨next', es', result, ?_, ?_, ?_⟩
    · simpa only [pulled, List.append_assoc, List.singleton_append] using after'
    · rw [clock]
      exact atTime'
    · rw [clock]
      exact after'.onTime onTime'

/-- A row write either clears the marker or leaves it at the same record.
The storage law supplies the exact readback of the selected and other slots. -/
theorem WaitersAccounted.of_row_write
    {laws : TcpStorageLaws mem} {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (marker : row.incarnation.wait_v6 = 0#u64 ∨ TcpEffect.waiter row = TcpEffect.waiter old) :
    WaitersAccounted (mem := mem) after waits := by
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 before.rows at_ old back select row
  intro i found ⟨count, counted, inside, read⟩ marked
  have oldCount := sameCount.symm.trans (written ▸ counted)
  have read := (congrArg
    (fun table => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i) written).symm.trans read
  rw [readBack] at read
  by_cases chosen : i = at_
  · subst i
    rw [ite_eq_left rfl] at read
    obtain rfl := Option.some.inj (Library.ok_inj read)
    rcases marker with gone | kept
    · exact (marked gone).elim
    · obtain ⟨entry, _, seen, readMut⟩ := laws.rows.1 before.rows at_
      have entryEq := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
      change entry = some old at entryEq
      rw [entryEq] at seen
      have gen : row.generation.val = old.generation.val := congrArg Prod.fst kept
      have token : row.incarnation.wait_v6 = old.incarnation.wait_v6 := congrArg Prod.snd kept
      have nameEq : slotRecordId at_ row = slotRecordId at_ old := by
        unfold slotRecordId
        rw [UScalar.eq_of_val_eq gen]
      rw [token, nameEq]
      exact accounted at_ old ⟨count, oldCount, inside, seen⟩ (fun gone => marked (token.trans gone))
  · rw [ite_eq_right chosen] at read
    exact accounted i found ⟨count, oldCount, inside, read⟩ marked

theorem WaitersAccounted.of_tick_row
    {laws : TcpStorageLaws mem} {before after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {at_ : Usize} {now : U64} {closed : Bool}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) :
    WaitersAccounted (mem := mem) after waits := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run with
  | vacant slot =>
    exact accounted.of_same_rows (laws.rows.2.2.2 _ _ _ slot)
  | live slot tick =>
    dsimp only [TcpLayerTickRowForTake.TickRun] at tick
    apply accounted.of_row_write (laws := laws) slot rfl
    right
    split at tick
    · have same := TcpEffect.tick_waiter tick
      exact same
    · obtain rfl := tick
      rfl

private theorem record_waiting
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    {time token : Nat} (record : Option Nat)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log (h ++ [.deferred time])) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s
      (log ++ [.resolution (.waiting token record)]) (h ++ [.waiting token, .deferred time]) := by
  let event : CallsEv Msg := .resolution (.waiting token record)
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have neutral : TcpLayerTopCloseLog.Neutral event :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => nomatch h⟩
  have sameHost : toHostLog (log ++ [event]) = toHostLog log := by
    rw [toHostLog_append]
    exact List.append_nil _
  have sameLatest : r.latest (log ++ [event]) = r.latest log := by
    dsimp only [r]
    rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
    exact Nat.max_zero _
  have kept : Kept r tcpReading (log ++ [event]) (h ++ [.waiting token, .deferred time]) := by
    refine ⟨allowed_resolution_snoc _ related.kept.allowed, ?_, ?_, ?_, ?_⟩
    · have prior := related.kept.below
      rw [tookBelow_append] at prior
      simp only [tookBelow, tcpReading, Option.toList_none, List.append_nil] at prior
      rw [List.flatMap_append, tookBelow_append, prior]
      rfl
    · have prior := related.kept.above
      rw [tookAbove_append] at prior
      simp only [tookAbove, List.append_nil] at prior
      rw [List.flatMap_append, tookAbove_append, prior]
      simp [r, tcpHostForm, form, event, CallsEv.above, tookAbove]
    · simpa [r, tcpHostForm, form, Rfc.madeUp, List.flatMap_append, event, CallsEv.up] using related.kept.up
    · simpa [r, tcpHostForm, form, Rfc.madeDown, List.flatMap_append, event, CallsEv.down] using related.kept.down
  have clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s (log ++ [event]) :=
    { related.clock_inv with
      non_decreasing := kept.allowed.2.2.2.1
      clock_eq := related.clock_inv.clock_eq.trans sameLatest.symm
      host_time_le := by rw [sameHost]; exact related.clock_inv.host_time_le }
  have sameOwed := TcpLayerTopCloseLog.owedState_neutral neutral log []
  have sameReports := TcpLayerTopCloseLog.pendingReports_neutral neutral log []
  simp only [List.append_nil] at sameOwed sameReports
  have queue : HostQueueInv mem laws s (log ++ [event]) :=
    { related.host_queue with
      owed_match := by unfold HostOwedMatch; rw [sameOwed]; exact related.host_queue.owed_match
      deferred_row_logged := fun i row present live deferred =>
        List.mem_append_left _ (related.host_queue.deferred_row_logged i row present live deferred)
      pending_reports_match := by
        obtain ⟨pending, before, unique, flags, members⟩ := related.host_queue.pending_reports_match
        exact ⟨pending, sameReports.trans before, unique, flags, members⟩ }
  obtain ⟨cs, witness⟩ := related.witness
  have after := TcpLayerTopRowsInvPlusHost.rowsWitnessAt_of_same_rows_same_hostLog
    (s' := s) (cs := cs) witness rfl (fun _ _ => Iff.rfl) sameHost (Nat.le_refl _)
    (fun _ _ => List.mem_append_left _)
    (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key neutral
      (fun _ _ h => nomatch h) (Nat.le_of_eq sameLatest.symm))
  exact ⟨kept, clock, queue, ⟨cs, after⟩, sameHost.symm ▸ related.no_wire_close,
    sameHost.symm ▸ related.no_rtt_cleared, sameHost.symm ▸ related.open_first⟩

/-- Register the actual output that deferred. Only a connection row can
own a waiter; a reset still records the lower layer's wait receipt. -/
theorem waiting_v6_extends_resolution_trace
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv} {log : List (CallsEv Msg)}
    {now : U64} {hd : fictionet_core.layer.Header Rd}
    (token : U64) (nonzero : token ≠ 0#u64)
    (before : ∃ log, TcpTopInvPlus mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : OpenResolutionRel mem laws config key cookieKey deviceMtu offered log h) :
    let r := openResolutionForm config deviceMtu key cookieKey
    ∃ marked next events record,
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      (∀ nm, record = some nm → CallsEv.deferred (effNow offered now).val nm ∈ events) ∧
      OpenResolutionRel mem laws config key cookieKey deviceMtu next
        (log ++ events ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) (events ++ [.resolution (.waiting token.val record)]) ∧
      OnTime r log (events ++ [.resolution (.waiting token.val record)])
        (r.clock log now) (r.clock log now) := by
  obtain ⟨ready, waits, trace, _, accounted⟩ := related
  obtain ⟨marked, next, waited, deferred, events, kept, atTime, onTime, effect⟩ :=
    tcp_waiting_plus prepareKeeps token before prepared ready
  have noResolution := resolutions_of_ordinary ready kept (quiet := rfl)
  have recordWait (record : Option Nat)
      (stillAccounted : WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.waiting token.val record))) :
      OpenResolutionRel mem laws config key cookieKey deviceMtu next
        (log ++ events ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
    have extended := record_waiting (token := token.val) record kept
    refine ⟨extended, _, ?_, ResolutionHistoryAgrees.of_kept extended, stillAccounted⟩
    rw [resolutions_append, resolutions_append, noResolution, List.append_nil]
    exact trace.snoc (fun zero => nonzero (UScalar.eq_of_val_eq zero))
  have timed (record : Option Nat)
      (after : OpenResolutionRel mem laws config key cookieKey deviceMtu next
        (log ++ events ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)])) :
      let r := openResolutionForm config deviceMtu key cookieKey
      r.At (r.clock log now) (events ++ [.resolution (.waiting token.val record)]) ∧
      OnTime r log (events ++ [.resolution (.waiting token.val record)])
        (r.clock log now) (r.clock log now) := by
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let waiting : CallsEv Msg := .resolution (.waiting token.val record)
    let nextLog := log ++ events ++ [waiting]
    have clock : (openResolutionForm config deviceMtu key cookieKey).clock log now = r.clock log now :=
      resolution_clock log now
    have waitUntimed : ∀ e ∈ [waiting], ∀ t, r.time e = some t → False := by
      intro e member t atTime
      obtain rfl := List.mem_singleton.mp member
      cases atTime
    have appended : r.At (r.clock log now) (events ++ [waiting]) :=
      at_append atTime (fun e member t timed => (waitUntimed e member t timed).elim)
    dsimp only
    rw [clock]
    refine ⟨appended, ?_⟩
    rintro ⟨suffix, own, future, finished, _⟩
    have recoverable := onTime ⟨suffix, own, future, finished⟩
    have clockAfter : r.latest nextLog ≤ r.clock log now := by
      have baseClock := latest_le_at appended
      have nowClock : r.latest log ≤ r.clock log now := Nat.le_max_right _ _
      unfold nextLog
      rw [List.append_assoc, TcpLayerTopCloseLog.latest_append]
      exact Nat.max_le.mpr ⟨nowClock, baseClock⟩
    have sameHost : toHostLog nextLog = toHostLog (log ++ events) := by
      unfold nextLog
      rw [toHostLog_append]
      exact List.append_nil _
    have sameOwed : owedState nextLog = owedState (log ++ events) := by
      unfold nextLog owedState
      rw [owedFrom_append]
      cases owedFrom OwedState.empty (log ++ events) <;> rfl
    have replay := recoverable_of_report_queue after.1.kept.allowed clockAfter sameHost sameOwed
      (fun _ _ member => List.mem_append_left _ member) recoverable
    obtain ⟨_, _, trace', _, _⟩ := after
    simpa only [List.append_assoc, openResolutionForm] using recoverable_with_resolution trace' replay
  cases selected : offered.prepared with
  | Nothing => simp [selected] at effect
  | Reset =>
    have same : next.rows = offered.rows := by simpa only [selected] using effect
    exact ⟨marked, next, events, none, waited, deferred, (fun _ eq => by cases eq),
      recordWait none (accounted.of_same_rows same),
      timed none (recordWait none (accounted.of_same_rows same))⟩
  | Row i =>
    simp only [selected] at effect
    obtain ⟨⟨row, present, stored, event⟩, other⟩ := effect
    have keptWait := recordWait (some (slotRecordId i row)) (accounted.marked present stored other)
    refine ⟨marked, next, events, some (slotRecordId i row), waited, deferred, ?_,
      keptWait, timed _ keptWait⟩
    intro _ eq
    cases eq
    exact event

theorem tcp_resolution_waiting_within
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv} {g : List (CallsEv Msg)} {T : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U64) (nonzero : token ≠ 0#u64)
    (before : Within (OpenResolutionRel mem laws config key cookieKey deviceMtu)
      (openResolutionForm config deviceMtu key cookieKey) g T s prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s T = ok (some hd, offered))
    (related : Within (OpenResolutionRel mem laws config key cookieKey deviceMtu)
      (openResolutionForm config deviceMtu key cookieKey) g T offered h) :
    ∃ marked next,
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked T = ok next ∧
      Within (OpenResolutionRel mem laws config key cookieKey deviceMtu)
        (openResolutionForm config deviceMtu key cookieKey) g T next
        (h ++ [.waiting token.val, .deferred (callTime T)]) := by
  obtain ⟨priorLog, initial, _⟩ := before
  obtain ⟨log, ready, stamped⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, _, kept, atTime, onTime⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero ⟨priorLog, initial.1⟩ prepared ready
  exact ⟨marked, next, waitRun, deferRun,
    Within.grow stamped (by simpa only [List.append_assoc] using kept) atTime onTime⟩

#print axioms tcp_resolution_waiting_within
#print axioms waiting_v6_extends_resolution_trace

end TcpLayerTopJoin
