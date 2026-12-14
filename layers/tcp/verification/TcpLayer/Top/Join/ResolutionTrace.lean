import RfcFormTcpCalls.Resolution
import TcpLayer.Top.Join.ResolutionFailed
import TcpLayer.Top.Join.ResolutionWaiting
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

/-- Retain the order of the lower layer's waits and failures. Record names
and retirements are visible only to TCP. -/
def ResolutionHistoryAgrees (history : List ResolutionEvent) (crossed : List LayerEv) : Prop :=
  history.filterMap (fun event => match event with
    | .waiting token _ => some (Sum.inl token : Sum Nat Nat)
    | .failed token _ => some (.inr token)
    | .retired _ => none) =
  crossed.filterMap (fun event => match event with
    | .waiting token => some (.inl token)
    | .failed token => some (.inr token)
    | _ => none)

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
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next log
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
    simp [agrees]
  cases selected : offered.prepared with
  | Nothing => simp [selected] at effect
  | Reset =>
    exact ⟨marked, next, log, none, waited, deferred, (fun _ eq => by cases eq), kept,
      trace.snoc (valid none), crossed none, accounted.of_same_rows (by simpa only [selected] using effect)⟩
  | Row i =>
    simp only [selected] at effect
    obtain ⟨⟨row, present, stored, event⟩, other⟩ := effect
    refine ⟨marked, next, log, some (slotRecordId i row), waited, deferred, ?_, kept,
      trace.snoc (valid _), crossed _, accounted.marked present stored other⟩
    intro _ eq
    cases eq
    exact event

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
      ResolutionTrace (history ++ [.failed token.val names])
        (resolutionWaitStep waits (.failed token.val names)) ∧
      ResolutionHistoryAgrees (history ++ [.failed token.val names]) (h ++ [.failed token.val]) ∧
      WaitersAccounted (mem := mem) next (resolutionWaitStep waits (.failed token.val names)) ∧
      let reports := TcpLayerTopTimersRowUnsentCond.recordResolutionReports pending names
      reports.Nodup ∧
      (∀ i row, SlotSome mem next i row →
        (row.reports.pending = true ↔ rowPendingReports row ≠ [])) ∧
      ∀ nm report, (nm, report) ∈ reports ↔
        ∃ i row, SlotSome mem next i row ∧ slotRecordId i row = nm ∧ report ∈ rowPendingReports row := by
  obtain ⟨next, pending, names, run, slots, old, distinct, matched, noDup, flags, members, _⟩ :=
    failed_v6_report_callback now token countRead queue
  have nonzeroVal : token.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
  have valid : (ResolutionEvent.failed token.val names).valid waits := by
    refine ⟨nonzeroVal, distinct, fun nm listed => ?_⟩
    obtain ⟨i, row, seen, id, marker, _⟩ := (matched nm).mp listed
    rw [← id, ← marker]
    exact accounted i row seen (fun zero => nonzero (marker.symm.trans zero))
  have crossed : ResolutionHistoryAgrees (history ++ [.failed token.val names]) (h ++ [.failed token.val]) := by
    unfold ResolutionHistoryAgrees at agrees ⊢
    simp [agrees]
  refine ⟨next, pending, names, run, old, trace.snoc valid, crossed, ?_, noDup, flags, members⟩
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

#print axioms waiting_v6_extends_resolution_trace
#print axioms failed_v6_extends_resolution_trace

end TcpLayerTopJoin
