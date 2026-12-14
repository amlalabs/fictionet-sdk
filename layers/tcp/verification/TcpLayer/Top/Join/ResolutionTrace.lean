import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Top.Join.ResolutionActiveFailure
import TcpLayer.Top.Join.ResolutionWaiting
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

/-- Releasing a lower deferral changes the scheduling fields and
leaves the resolution marker associated with the same record. -/
theorem WaitersAccounted.of_unblocked
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before after : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu before log h)
    (run : (tcpTakes mem).LayerInst.unblocked before = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at run
  split at run
  · obtain ⟨_, _, rows, _, _⟩ := related.witness
    obtain ⟨table, cleared, _, slots⟩ :=
      TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows before (fun _ =>
        let ⟨n, counted, _⟩ := rows.1.count_ok; ⟨n, counted⟩)
    obtain rfl := Library.ok_inj (cleared.symm.trans run)
    intro i row present marked
    obtain ⟨prior, old, rfl⟩ := (slots i row).mp present
    obtain ⟨owes, cold, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq _ prior
    rw [shaped] at marked ⊢
    exact accounted i prior old marked
  · obtain rfl := Library.ok_inj run
    exact accounted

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
    {s offered : Tcp M Bf Rn Rw Ow} {prior h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header Rd}
    {history : List ResolutionEvent} {waits : Nat → Option Nat}
    (token : U64) (nonzero : token ≠ 0#u64)
    (before : ∃ log, TcpTopInvPlus mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : ∃ log, TcpTopInvPlus mem laws config key cookieKey deviceMtu offered log h)
    (trace : ResolutionTrace history waits) (agrees : ResolutionHistoryAgrees history h)
    (accounted : WaitersAccounted (mem := mem) offered waits) :
    ∃ marked next log record,
      (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      (∀ nm, record = some nm → CallsEv.deferred (effNow offered now).val nm ∈ log) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ [.resolution (.waiting token.val record)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      ResolutionTrace (history ++ [.waiting token.val record])
        (resolutionWaitStep waits (.waiting token.val record)) ∧
      ResolutionHistoryAgrees (history ++ [.waiting token.val record])
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.waiting token.val record)) := by
  obtain ⟨marked, next, waited, deferred, log, kept, effect⟩ :=
    tcp_waiting_plus prepareKeeps token before prepared related
  have valid (record) : (ResolutionEvent.waiting token.val record).valid waits :=
    fun zero => nonzero (UScalar.eq_of_val_eq zero)
  have crossed record : ResolutionHistoryAgrees (history ++ [.waiting token.val record])
      (h ++ [.waiting token.val, .deferred (callTime now)]) := by
    unfold ResolutionHistoryAgrees at agrees ⊢
    simp [ResolutionEvent.input, agrees]
  cases selected : offered.prepared with
  | Nothing => simp [selected] at effect
  | Reset =>
    exact ⟨marked, next, log, none, waited, deferred, (fun _ eq => by cases eq), record_waiting none kept,
      trace.snoc (valid none), crossed none, accounted.of_same_rows (by simpa only [selected] using effect)⟩
  | Row i =>
    simp only [selected] at effect
    obtain ⟨⟨row, present, stored, event⟩, other⟩ := effect
    refine ⟨marked, next, log, some (slotRecordId i row), waited, deferred, ?_, record_waiting _ kept,
      trace.snoc (valid _), crossed _, accounted.marked present stored other⟩
    intro _ eq
    cases eq
    exact event

#print axioms waiting_v6_extends_resolution_trace

end TcpLayerTopJoin
