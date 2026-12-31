import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Steps
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries

/-! # The log with the steps of `Layer::deferred` for a row

`deferred` logs that the connection's segment was put off, and, when the timer or the count starts, `lowerDeferred` in
the connection's own log. The layer's reading is kept through both. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn}

private theorem clock_le (now : U64) : s.clock.val ≤ (effNow s now).val := by
  rw [effNow_val]
  exact Nat.le_max_right _ _

theorem deferred_kept (now : U64) (nm : Nat) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ [.deferred (effNow s now).val nm]) h := by
  obtain ⟨owed, owes, -⟩ := rel.host_queue.owed_match
  obtain ⟨reports, waits, -⟩ := rel.host_queue.pending_reports_match
  refine TcpLayerTopTimersReset.kept_append_same_host_silent rel.kept rfl rfl rfl rfl rfl ⟨owed, ?_⟩ ⟨reports, ?_⟩
    (TcpLayerTopTimersReset.nonDecreasing_append_singleton rel.clock_inv.non_decreasing
      (fun e inside t at_ => (TcpLayerTopTimersReset.calls_time_le_clock rel.clock_inv e inside t at_).trans (clock_le now)) rfl)
  · unfold owedState at owes ⊢
    rw [owedFrom_append, owes]
    rfl
  · unfold pendingReports at waits ⊢
    rw [pendingReportsFrom_append, waits]
    rfl

/-- The log with the segment, or the probe, whose timer or count starts. -/
theorem first_deferred_kept {inc : Inc Msg} {pre : List (Inc Msg)} (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc) (four : HasFourTuple row.state)
    (last : cs (slotRecordId at_ row) = pre ++ [inc]) :
    let entry : Entry Msg := .lowerDeferred (effNow s now).val (UInt32.ofNat row.send.una.val)
      (decide (row.send.una = row.send.iss))
    let after := l ++ [.deferred (effNow s now).val (slotRecordId at_ row),
      TcpLayerTopTimersChosen.firstDeferredEvent at_ row (effNow s now)]
    Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading after h ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog after)
        (TcpLayerTopTimersTickReads.csAppend cs (slotRecordId at_ row) pre inc [.entry entry]) (tcpCookieTags cookieKey) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log ++ [entry]) inc.start.isReopened
        (cookie := inc.own.any Ev.isRebuilt) := by
  intro entry after
  obtain ⟨-, -, lastSelected, matched⟩ := active
  have same : toHostLog (l ++ [CallsEv.deferred (effNow s now).val (slotRecordId at_ row)]) = toHostLog l := by
    rw [toHostLog_append]
    exact List.append_nil _
  have host : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ (effNow s now).val := fun e inside t at_ =>
    (rel.clock_inv.host_time_le e inside t at_).trans (clock_le now)
  have calls : ∀ e ∈ l ++ [CallsEv.deferred (effNow s now).val (slotRecordId at_ row)], ∀ t, e.time = some t →
      t ≤ (effNow s now).val := by
    intro e inside t time
    rcases List.mem_append.mp inside with old | new
    · exact (TcpLayerTopTimersReset.calls_time_le_clock rel.clock_inv e old t time).trans (clock_le now)
    · obtain rfl := List.mem_singleton.mp new
      cases time
      exact le_rfl
  obtain ⟨kept, record, pending, -⟩ :=
    TcpLayerTopTimersTickReads.kept_append_firstDeferred (deferred_kept now _ rel) (same ▸ reads)
      (same ▸ matched.in_names) last (effNow s now).val (UInt32.ofNat row.send.una.val)
      (decide (row.send.una = row.send.iss)) calls (same ▸ host)
      (TcpLayerTopRecoverable.entries_time_le_of_hostReads reads host matched.in_names inc
        (List.mem_of_getLast? lastSelected))
      matched.not_ended matched.no_pending_obl (same ▸ rows.handOffs_complete) rows.timers_kept.append
  have event : TcpLayerTopTimersChosen.firstDeferredEvent at_ row (effNow s now) =
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry entry⟩) := by
    unfold TcpLayerTopTimersChosen.firstDeferredEvent
    rw [← matched.pair_eq four]
  have history : entries (TcpLayerTopTimersTickReads.extendMany inc [.entry entry]).log = entries inc.log ++ [entry] := by
    rw [TcpLayerTopTimersTickReads.extendMany_log, TcpLayerTopDataRfc.entries_snoc_entry]
  have shape : after = l ++ [.deferred (effNow s now).val (slotRecordId at_ row)] ++
      [.host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry entry⟩)] := by
    rw [← event, List.append_assoc]
    rfl
  rw [shape, ← history]
  exact ⟨kept, record, (by exact_flag pending)⟩

end TcpLayerTopRowsInvPlusPrepare
