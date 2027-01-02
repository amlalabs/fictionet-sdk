import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Top.Join.ResolutionActiveFailure
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Top.Join.ResolutionWaiting
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Lemmas.RowsInvPlus.Host.Unblocked
import TcpLayer.Inv.OrphansShut

/-! Read the local resolution trace against the native connection rows. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus
open Machines Machines.Calls
open TcpLayerStepClock (effNow)

open TcpLayerTopTimersRowUnsentCond (LossDue LossesDue)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem WaitersAccounted.marked
    {before next : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {at_ : Usize} {row : conn.Conn Bf Rn} {token : U128}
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

theorem tcp_resolution_unblocked
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s log h)
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    ∃ next, (tcpTakes mem).LayerInst.unblocked s = ok next ∧
      OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next log h := by
  obtain ⟨base, named, waits, trace, agrees, accounted, held, lost, skips, leads⟩ := related
  obtain ⟨next, run, kept⟩ := TcpLayerTopRowsInvPlusHost.unblocked_step_plus base
  obtain ⟨_, _, rows, _⟩ := base.witness
  obtain ⟨_, counted, _⟩ := rows.1.count_ok
  have frame : RowsKept mem s next := (RowsKept.refl s).of_unblocked laws counted run
  have stable : ClearsWaits mem s next [] := .of_stable (.of_unblocked laws (fun _ => rfl) (fun marked row => by
    obtain ⟨_, _, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq marked row
    rw [shaped]) run)
  have host := TcpLayerNoHangs.unblocked_kept (scope := .still) laws ⟨_, counted⟩ run
  refine ⟨next, run, kept, ?_, waits, trace, agrees, accounted.of_rowsKept frame, held.of_same_log frame stable, lost, skips,
    leads.of_same_log base kept frame (host.stays id) (TcpTop.NumbersKept.of_kept host).settled⟩
  simpa only [List.append_nil] using named.of_holders (es := []) lasting (by simp)
    (fun _ => not_nameGiven_nil) (fun _ _ => .nil) (fun _ => NoneGiveUp.nil.unreleased) frame.holders
    (by simpa only [List.append_nil] using named.opened)

private theorem record_waiting
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    {time token : Nat} (record : Option Nat)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log (h ++ [.deferred time])) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s
      (log ++ [.resolution (.waiting token record)]) (h ++ [.waiting token, .deferred time]) := by
  let event : CallsEv Msg := .resolution (.waiting token record)
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have neutral : TcpLayerTopCloseLog.Neutral event :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, nofun, rfl⟩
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
  have clock : ClockInv mem laws config key cookieKey deviceMtu s (log ++ [event]) :=
    related.clock_inv.frame [.log] (by clock_same) <| by
      clock_rest
      case non_decreasing => exact kept.allowed.2.2.2.1
      case clock_eq => exact related.clock_inv.clock_eq.trans sameLatest.symm
      case host_time_le => rw [sameHost]; exact related.clock_inv.host_time_le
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
      (fun _ _ h => nomatch h) (Nat.le_of_eq sameLatest.symm)) witness.2.1.1.timers_kept.append
  exact ⟨kept, clock, queue, ⟨cs, after⟩, sameHost.symm ▸ related.only_logged, sameHost.symm ▸ related.opened⟩

/-- Register the actual output that deferred. Only a connection row can
own a waiter; a reset still records the lower layer's wait receipt. -/
theorem waiting_v6_extends_resolution_trace
    {laws : TcpStorageLaws mem} {priorConfig config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv} {log : List (CallsEv Msg)}
    {now : U64} {hd : fictionet_core.layer.Header Rd}
    (token : U128) (nonzero : token ≠ 0#u128)
    (before : ∃ log, TcpTopInvPlus mem laws priorConfig key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled offered log h)
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    let r := openResolutionForm config deviceMtu key cookieKey settled
    ∃ marked next events record,
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      ((∀ nm, record = some nm → CallsEv.deferred (effNow offered now).val nm ∈ events) ∧
        resolutions events = [] ∧ (record.isSome = true ↔ ∃ i, offered.prepared = .Row i)) ∧
      OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next
        (log ++ events ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) (events ++ [.resolution (.waiting token.val record)]) ∧
      OnTime r log (events ++ [.resolution (.waiting token.val record)])
        (r.clock log now) (r.clock log now) := by
  have before_ := related
  obtain ⟨ready, named, waits, trace, _, accounted, held, lost, _, leads⟩ := related
  obtain ⟨marked, next, waited, deferred, events, kept, atTime, onTime, owed, effect⟩ :=
    tcp_waiting_plus prepareKeeps token before prepared ready
  have noResolution := resolutions_of_ordinary ready kept (quiet := rfl)
  have chosen : offered.prepared = .Reset ∨ ∃ i row, offered.prepared = .Row i ∧
      SlotSome mem offered i row ∧ HasFourTuple row.state := by
    obtain ⟨_, start⟩ := before
    obtain ⟨_, _, chosen⟩ := TcpLayerTopTimersBurstHost.prepare_retry_flight_spec now start.toRel prepared
    exact (chosen hd rfl).imp_right fun ⟨i, row, selected, present, ready⟩ =>
      ⟨i, row, selected, present, ready.live⟩
  have rows :=
    RowsRel.of_waiting laws (chosen.imp_right fun ⟨i, row, selected, present, _⟩ => ⟨i, row, selected, present⟩)
      waited deferred
  have known := leads.known
  have numbers := TcpTop.NumbersKept.of_waiting (scope := .still) laws waited
  have settledKept := (numbers.trans (.of_deferred laws (numbers.counted ready.counted) deferred)).settled
  have leads := before_.leads_of_silent kept (leads.free.of_rows before_.pairsOnce (rows.mono fun _ _ _ => (·.2)))
    (leads.waits.owed_after ready kept (by simp [MayOpen]) owed (rows.connections id))
    (known.kept ready kept settledKept (by simp))
  have holders : HoldersKept mem offered next := rows.mono fun _ _ _ => (·.1)
  have unwaiting := unwaiting_of_resolutions noResolution
  have recordWait (record : Option Nat)
      (stillAccounted : WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.waiting token.val record)))
      (stillHeld : WaitersHeld mem next (log ++ events ++ [.resolution (.waiting token.val record)])) :
      OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next
        (log ++ events ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
    have extended := record_waiting (token := token.val) record kept
    have namedAfter : NamesOk mem settled next (log ++ events ++ [.resolution (.waiting token.val record)]) := by
      rw [List.append_assoc] at extended ⊢
      exact named.of_quiet lasting ready.kept extended.kept extended.only_logged (by simp [tookAbove]) holders (by
        rw [← List.append_assoc]
        exact (named.opened.of_quiet ready.kept kept.toRel (by simp [tookAbove]) atTime).of_hostless rfl)
    have knownAfter : TcpTop.HandshakesKnown mem next (log ++ events ++ [.resolution (.waiting token.val record)]) := by
      rw [List.append_assoc] at extended ⊢
      exact known.kept ready extended settledKept (by simp)
    refine ⟨extended, namedAfter, _, ?_, ResolutionHistoryAgrees.of_kept extended, stillAccounted, stillHeld,
      (lost.append (.of_crossed rfl ready.kept kept.kept (by simp))).append (by simp [LossesDue, LossDue]),
      (before_.skips_of_silent kept).resolution,
      leads.free, leads.syns.append .of_noSyn, leads.waits.kept kept
        (extended.host_queue.owed_match.imp fun _ => And.left) (by simp [opens]) (.of_same rfl rfl rfl)
        fun _ row slot four => ⟨row, slot, .refl four⟩,
      knownAfter⟩
    rw [resolutions_append, resolutions_append, noResolution, List.append_nil]
    exact trace.snoc (fun zero => nonzero (UScalar.eq_of_val_eq zero))
  have timed (record : Option Nat)
      (after : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled next
        (log ++ events ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)])) :
      let r := openResolutionForm config deviceMtu key cookieKey settled
      r.At (r.clock log now) (events ++ [.resolution (.waiting token.val record)]) ∧
      OnTime r log (events ++ [.resolution (.waiting token.val record)])
        (r.clock log now) (r.clock log now) := by
    let r := tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled
    let waiting : CallsEv Msg := .resolution (.waiting token.val record)
    let nextLog := log ++ events ++ [waiting]
    have clock : (openResolutionForm config deviceMtu key cookieKey settled).clock log now = r.clock log now :=
      resolution_clock log now
    have waitUntimed : ∀ e ∈ [waiting], ∀ t, r.time e = some t → False := by
      intro e member t atTime
      obtain rfl := List.mem_singleton.mp member
      cases atTime
    have atNow : r.At (r.clock log now) events := by
      rw [strict_clock]
      exact atTime
    have onNow : OnTime r log events (r.clock log now) (r.clock log now) := by
      rw [strict_clock]
      exact onTime_strict (hostReceiveRefusedOk_prefix after.2.1.refused) onTime
    have appended : r.At (r.clock log now) (events ++ [waiting]) :=
      at_append atNow (fun e member t timed => (waitUntimed e member t timed).elim)
    dsimp only
    rw [clock]
    refine ⟨appended, ?_⟩
    rintro ⟨suffix, own, future, finished, _⟩
    have recoverable := onNow ⟨suffix, own, future, finished⟩
    have clockAfter : r.latest nextLog ≤ r.clock log now := by
      have baseClock := latest_le_at appended
      have nowClock : r.latest log ≤ r.clock log now := Nat.le_max_right _ _
      unfold nextLog
      rw [List.append_assoc, strict_latest, TcpLayerTopCloseLog.latest_append]
      rw [strict_latest] at baseClock nowClock
      exact Nat.max_le.mpr ⟨nowClock, baseClock⟩
    have sameHost : toHostLog nextLog = toHostLog (log ++ events) := by
      unfold nextLog
      rw [toHostLog_append]
      exact List.append_nil _
    have sameOwed : owedState nextLog = owedState (log ++ events) := by
      unfold nextLog owedState
      rw [owedFrom_append]
      cases owedFrom OwedState.empty (log ++ events) <;> rfl
    have replay := recoverable_of_report_queue (kept_strict after.1.kept after.2.1.refused).allowed clockAfter sameHost sameOwed
      (fun _ _ member => List.mem_append_left _ member) (fun _ runs => runs.append) recoverable
    simpa only [List.append_assoc, openResolutionForm] using
      recoverable_open after.1 (open_resolution_kept after).allowed replay
  cases selected : offered.prepared with
  | Nothing => simp [selected] at effect
  | Reset =>
    have same : next.rows = offered.rows := by simpa only [selected] using effect
    have stillHeld : WaitersHeld mem next (log ++ events ++ [.resolution (.waiting token.val none)]) :=
      (held.of_rowsKept unwaiting (.of_rows same) (.of_rows same)).of_rowsKept (by simp)
        (RowsKept.refl (opens := fun _ => False) next) (.of_rows rfl)
    have keptWait := recordWait none (WaitersAccounted.of_same_rows same accounted) stillHeld
    exact ⟨marked, next, events, none, waited, deferred,
      ⟨(fun _ eq => by cases eq), noResolution, by simp⟩, keptWait, timed none keptWait⟩
  | Row i =>
    simp only [selected] at effect
    obtain ⟨⟨row, present, stored, event⟩, other⟩ := effect
    -- The record of the row that begins to wait is in the log: the row is that of an open connection.
    have named : slotRecordId i row ∈ TcpProtoSpec.HostForm.names (toHostLog log) := by
      obtain reset | ⟨j, old, chose, prior, live⟩ := chosen
      · cases selected.symm.trans reset
      · cases selected.symm.trans chose
        obtain ⟨_, _, ⟨rows, _⟩, _⟩ := ready.witness
        obtain ⟨_, _, matched, _⟩ := ((rows.slot_wf i old prior).connected live).matched
        obtain ⟨found, there, same⟩ := holders.back i row present
        rw [same.id_eq i, SlotSome.unique there prior]
        exact matched.in_names
    have keptWait := recordWait (some (slotRecordId i row)) (accounted.marked present stored other)
      (held.of_waiting unwaiting present stored named other)
    refine ⟨marked, next, events, some (slotRecordId i row), waited, deferred, ⟨?_, noResolution, by simp⟩,
      keptWait, timed _ keptWait⟩
    intro _ eq
    cases eq
    exact event

theorem tcp_resolution_waiting_within
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {settled : Nat → Nat → Prop}
    (prepareKeeps : ∀ {s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv} {g : List (CallsEv Msg)} {T : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128) (nonzero : token ≠ 0#u128)
    (before : Within (OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled)
      (openResolutionForm config deviceMtu key cookieKey settled) g T s prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s T = ok (some hd, offered))
    (related : Within (OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled)
      (openResolutionForm config deviceMtu key cookieKey settled) g T offered h)
    (lasting : Lasting settled := by exact fun _ _ _ _ still => still) :
    ∃ marked next,
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked T = ok next ∧
      Within (OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled)
        (openResolutionForm config deviceMtu key cookieKey settled) g T next
        (h ++ [.waiting token.val, .deferred (callTime T)]) := by
  obtain ⟨priorLog, initial, _⟩ := before
  obtain ⟨log, ready, stamped⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, _, kept, atTime, onTime⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero ⟨priorLog, initial.1⟩ prepared ready lasting
  exact ⟨marked, next, waitRun, deferRun,
    Within.grow stamped (by simpa only [List.append_assoc] using kept) atTime onTime⟩

#print axioms tcp_resolution_waiting_within
#print axioms waiting_v6_extends_resolution_trace

end TcpLayerTopJoin
